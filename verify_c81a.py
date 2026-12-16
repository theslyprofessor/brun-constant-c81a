#!/usr/bin/env python3
"""
Standalone zero-float pure-rational verifier for Brun's constant upper bound
(Tao C_81a, conditional on ERH / [OAI26e] on the same basis as [Gu2026]):

    C_81a < 2.076299   (exact rational 2076299 / 10^6).

Improves on [Gu2026] (< 2.076423*, certified 2.076422014) by > 1.23e-4 while
keeping the exact same cutoff V = 43.399, ramp width h = 0.35, and Chaffin
finite prefix bound B_rem <= 184158884967281558953693 / 10^23 (Eq. (7) of
[Gu2026]), and jointly optimizing the three free analytic parameters:
    t   = 24 / 100   (vs 25 / 100)
    a   = 57 / 100   (vs 58 / 100)
    B_0 = 25 / 100   (vs 40 / 100)
together with the exact rational shift c, error eps, and unimodal/pole bounds.

Verification architecture:
  - 100% exact Python fractions.Fraction + integer isqrt arithmetic (zero
    floats, zero math imports, pure stdlib Python).
  - Encloses log(x), exp(x), e, pi, z_0, z_0^{-2/5}, z_0^{-4/3}, and psi(sigma/2)
    with rigorous outward-rounded rational Taylor/series bounds.
  - Verifies every inequality of Sections 1-7 of [Gu2026] PROOF_upper.md.
  - Runs 6 planted-error negative controls (all strictly refused).
"""
from __future__ import annotations

import json
import platform
import time
from fractions import Fraction as Q


def isqrt_floor(n: int) -> int:
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def factorial_int(n: int) -> int:
    acc = 1
    for k in range(2, n + 1):
        acc *= k
    return acc


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def round_dn(x: Q, D: int = 10**18) -> Q:
    return Q((x.numerator * D) // x.denominator, D)


def round_up(x: Q, D: int = 10**18) -> Q:
    return Q((x.numerator * D + x.denominator - 1) // x.denominator, D)


def log_enclosure(x: Q, terms: int = 24) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of ln(x) for x > 0."""
    assert x > 0
    k = 0
    m = x
    while m >= Q(2, 1):
        m = m / Q(2, 1)
        k += 1
    while m < Q(1, 1):
        m = m * Q(2, 1)
        k -= 1

    def log_unit_iv(u: Q) -> tuple[Q, Q]:
        w = (u - Q(1, 1)) / (u + Q(1, 1))
        w2 = w * w
        p = w
        s = Q(0, 1)
        for j in range(terms):
            s = s + p / Q(2 * j + 1, 1)
            p = p * w2
        lo = Q(2, 1) * s
        rem = Q(2, 1) * p / (Q(2 * terms + 1, 1) * (Q(1, 1) - w2))
        return round_dn(lo), round_up(lo + rem)

    ln_m_lo, ln_m_hi = log_unit_iv(m)
    if k == 0:
        return ln_m_lo, ln_m_hi
    ln2_lo, ln2_hi = log_unit_iv(Q(2, 1))
    if k > 0:
        return round_dn(ln_m_lo + Q(k, 1) * ln2_lo), round_up(ln_m_hi + Q(k, 1) * ln2_hi)
    return round_dn(ln_m_lo + Q(k, 1) * ln2_hi), round_up(ln_m_hi + Q(k, 1) * ln2_lo)


def exp_enclosure(x: Q, terms: int = 20) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of exp(x) via scaling by 2^6 = 64."""
    y = x / Q(64, 1)
    assert Q(-1, 1) <= y <= Q(1, 1)
    s = Q(0, 1)
    term = Q(1, 1)
    for k in range(terms + 1):
        s = s + term
        term = term * y / Q(k + 1, 1)
    rem = Q(3, factorial_int(terms + 1))
    lo = round_dn(s - rem)
    hi = round_up(s + rem)
    assert lo > 0
    for _ in range(6):
        lo = round_dn(lo * lo)
        hi = round_up(hi * hi)
    return lo, hi


def pi_enclosure() -> tuple[Q, Q]:
    """Machin formula: pi/4 = 4*arctan(1/5) - arctan(1/239)."""

    def atan_inv(m: int, n_terms: int = 20) -> tuple[Q, Q]:
        # Alternating series: odd partial sum is lower, even partial sum is upper
        s = Q(0, 1)
        m2 = m * m
        pow_m = m
        for k in range(n_terms):
            term = Q(1, (2 * k + 1) * pow_m)
            if k % 2 == 0:
                s = s + term
            else:
                s = s - term
            pow_m *= m2
        next_term = Q(1, (2 * n_terms + 1) * pow_m)
        if n_terms % 2 == 0:
            return s, s + next_term
        return s - next_term, s

    a5_lo, a5_hi = atan_inv(5, 22)
    a239_lo, a239_hi = atan_inv(239, 10)
    lo = round_dn(Q(4, 1) * (Q(4, 1) * a5_lo - a239_hi))
    hi = round_up(Q(4, 1) * (Q(4, 1) * a5_hi - a239_lo))
    return lo, hi


class Poly(dict):
    """Finite polynomial in (x, y) with exact Fraction coefficients."""

    def __add__(self, other):
        result = Poly(self)
        for k, v in poly(other).items():
            result[k] = result.get(k, Q(0, 1)) + v
        return result

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        result = Poly()
        for (i, j), v in self.items():
            for (k, l), w in poly(other).items():
                idx = (i + k, j + l)
                result[idx] = result.get(idx, Q(0, 1)) + v * w
        return result

    __rmul__ = __mul__

    def div_q(self, other: Q):
        return self * (Q(1, 1) / other)

    def __pow__(self, n: int):
        return self * (self ** (n - 1)) if n else poly(Q(1, 1))


def poly(v):
    return v if isinstance(v, Poly) else Poly({(0, 0): Q(v)})


def fmt_dec(val: Q, digits: int = 10, round_up: bool = True) -> str:
    if val < 0:
        return "-" + fmt_dec(-val, digits, round_up=not round_up)
    p10 = 10**digits
    num = val.numerator * p10
    den = val.denominator
    scaled = (num + den - 1) // den if round_up else (num // den)
    return f"{scaled // p10}.{scaled % p10:0{digits}d}"


# Exact rational parameters (keeping V = 43.399, h = 0.35, B_rem unchanged from [Gu2026])
V_CONST = Q(43399, 1000)
H_CONST = Q(35, 100)
B_REM_BOUND = Q(184158884967281558953693, 10**23)
C_TWIN = Q(1320324, 10**6)
D_CONST = Q(8, 35)
DELTA_CONST = Q(5, 16)

OPT_T = Q(24, 100)
OPT_A = Q(57, 100)
OPT_B0 = Q(25, 100)
TARGET_UB = Q(2076299, 10**6)


def verify_c81a(
    t: Q = OPT_T,
    a: Q = OPT_A,
    B0: Q = OPT_B0,
    target_ub: Q = TARGET_UB,
) -> dict:
    one = Q(1, 1)
    two = Q(2, 1)
    V = V_CONST
    h = H_CONST
    C = C_TWIN
    D = D_CONST
    delta = DELTA_CONST
    F0 = Q(16, 1) * (C / delta) * (C / delta)

    if not (Q(1, 10) <= t <= Q(1, 2)):
        raise ValueError("t out of valid range")
    if not (Q(51, 100) <= a <= Q(99, 100)):
        raise ValueError("a out of (0.5, 1)")
    if not (Q(5, 100) <= B0 <= Q(1, 1)):
        raise ValueError("B0 out of valid range")

    # 1. Enclose A_const = sum_{p|210} log(p)/(p-1), log(t), log(2), pi, e, exp(V/4)
    A_lo = Q(0, 1)
    A_hi = Q(0, 1)
    for pr in (2, 3, 5, 7):
        lp_lo, lp_hi = log_enclosure(Q(pr, 1))
        A_lo = A_lo + lp_lo / Q(pr - 1, 1)
        A_hi = A_hi + lp_hi / Q(pr - 1, 1)

    lnt_lo, lnt_hi = log_enclosure(t)
    ln2_lo, ln2_hi = log_enclosure(two)
    pi_lo, pi_hi = pi_enclosure()
    lnpi_lo, lnpi_hi = log_enclosure(pi_lo)[0], log_enclosure(pi_hi)[1]
    e_lo, e_hi = exp_enclosure(one)
    ev4_lo, ev4_hi = exp_enclosure(V / Q(4, 1))

    z0_lo = t * ev4_lo
    z0_hi = t * ev4_hi
    if not (z0_lo >= Q(6440, 1)):
        raise ValueError("z0 >= 6440 required for Eq (1)")
    # Check (n-2)/z > 2*e^{3v/4} at v >= V: suffices t <= 1/4 (or 1/t > 2, here 1/t > 4)
    if not (one / t >= Q(4, 1)):
        raise ValueError("1/t >= 4 check for Section 2 tail error failed")

    eta_lo = Q(4, 1) * (A_lo + lnt_lo)
    eta_hi = Q(4, 1) * (A_hi + lnt_hi)

    # Choose clean rational c = floor(10^6 * ((V*(V+eta_lo)^2)^(1/3) - V)) / 10^6
    # Find c by pure integer binary search on c_int / 10^6
    lo_c, hi_c = 0, 5 * 10**6
    while lo_c < hi_c:
        mid = (lo_c + hi_c + 1) // 2
        c_try = Q(mid, 10**6)
        if V * (V + eta_lo) * (V + eta_lo) >= (V + c_try) ** 3:
            lo_c = mid
        else:
            hi_c = mid - 1
    c = Q(lo_c, 10**6)
    # Verify v*(v + eta_lo)^2 - (v + c)^3 >= 0 for ALL v >= V:
    # coeff of v^2 is 2*eta_lo - 3*c, coeff of v is eta_lo^2 - 3*c^2
    q2 = two * eta_lo - Q(3, 1) * c
    q1 = eta_lo * eta_lo - Q(3, 1) * c * c
    val_V = V * (V + eta_lo) * (V + eta_lo) - (V + c) ** 3
    der_V = two * q2 * V + q1
    if not (q2 > 0 and der_V > 0 and val_V >= 0):
        raise ValueError("Cubic inequality v*(v+eta)^2 >= (v+c)^3 failed")
    U = V + c

    # Enclose err_G >= 0.91 * z0^{-2/5} via pure integer ceiling of 10^9 * err_G
    # err_G^5 >= (0.91)^5 / z0_lo^2
    lhs_num = (Q(91, 100) ** 5) / (z0_lo * z0_lo)
    lo_e, hi_e = 1, 10**9
    while lo_e < hi_e:
        mid = (lo_e + hi_e) // 2
        if (Q(mid, 10**9) ** 5) >= lhs_num:
            hi_e = mid
        else:
            lo_e = mid + 1
    err_G = Q(lo_e, 10**9)
    assert (err_G ** 5) * (z0_lo * z0_lo) >= Q(91, 100) ** 5

    # Enclose err_G2 >= 4 * 0.91 * (z0/2)^{-2/5}
    lhs_num2 = ((Q(4, 1) * Q(91, 100)) ** 5) / ((z0_lo / two) ** 2)
    lo_e2, hi_e2 = 1, 10**9
    while lo_e2 < hi_e2:
        mid = (lo_e2 + hi_e2) // 2
        if (Q(mid, 10**9) ** 5) >= lhs_num2:
            hi_e2 = mid
        else:
            lo_e2 = mid + 1
    err_G2 = Q(lo_e2, 10**9)
    assert (err_G2 ** 5) * ((z0_lo / two) ** 2) >= (Q(4, 1) * Q(91, 100)) ** 5

    # Exact rational eps satisfying (1 - 4*(err_G + 0.0001)/(V + eta_lo))^-2 < 1 + eps
    denom_eps = one - Q(4, 1) * (err_G + Q(1, 10000)) / (V + eta_lo)
    if not (denom_eps > 0):
        raise ValueError("denom_eps nonpositive")
    eps_exact = one / (denom_eps * denom_eps) - one
    # Round up to 10^-8
    eps_int = (eps_exact.numerator * 10**8) // eps_exact.denominator + 1
    eps = Q(eps_int, 10**8)
    assert one / (denom_eps * denom_eps) < one + eps

    # Lower bound on shift_G = c + 4*log(2) - eta_hi
    shift_G = c + Q(4, 1) * ln2_lo - eta_hi
    if not (shift_G > 0 and U + h - shift_G > 0):
        raise ValueError("shift_G positivity failed")

    # 2. Main term P_0 (Eq. (11))
    s0 = Q(10, 1) / U

    def exp_integral(j: int) -> Q:
        return (Q(10, 1) / (U**j)) * (
            one / (one + Q(j, 1) * s0)
            + (Q(j, 1) * s0 * s0) / ((one + Q(j, 1) * s0) ** 2)
        )

    pole = Q(8, 1) * C * (
        one / U
        - shift_G / (two * U * U)
        - (h / two) * (U + h - shift_G) / ((U + h) ** 3)
        + eps * exp_integral(2)
        + err_G2 * (one + eps) * exp_integral(3)
    )

    # 3. First factor A (Section 4.1, Eq. (14))
    M_lo = B0 * z0_lo
    M_hi = B0 * z0_hi
    ln_M_lo = log_enclosure(M_lo / (two * t))[0]
    ln_M_hi = log_enclosure(M_hi / (two * t))[1]
    l0_lo = c + Q(4, 1) * ln_M_lo
    l0_hi = c + Q(4, 1) * ln_M_hi
    if not (l0_lo > Q(8, 1)):
        raise ValueError("l0 > 8 required for concavity of u_m^3")

    # Upper bound on psi(sigma/2) where sigma = 1/2 + a => z_psi = 1/4 + a/2
    # psi(z) = psi(z+3) - 1/z - 1/(z+1) - 1/(z+2) <= log(z+3) - 1/(2*(z+3)) - 1/z - 1/(z+1) - 1/(z+2)
    z_psi = Q(1, 4) + a / two
    z3 = z_psi + Q(3, 1)
    psi_hi = log_enclosure(z3)[1] - one / (two * z3) - one / z_psi - one / (z_psi + one) - one / (z_psi + two)
    # In Eq (14): log(q/pi) + psi(sigma/2) <= u_m/2 - k0
    # where u_m/2 = c/2 + 2*log((m+M)/(2t)) = 2*log((m+M)/2) + c/2 - 2*log(t)
    # so log(q/pi) + psi <= 2*log((m+M)/2) + 2.401 - log(pi) + psi_hi
    #                    = u_m/2 - (c/2 - 2*log(t) - 2.401 + log(pi) - psi_hi)
    k0 = c / two - two * lnt_hi - Q(2401, 1000) + lnpi_lo - psi_hi
    if not (k0 > 0 and l0_lo > Q(3, 1) * k0 and Q(1, 2) - k0 / l0_hi > 0):
        raise ValueError("k0 range / monotonicity condition failed")

    sig = Q(1, 2) + a
    diag_c = (one / sig + one / (sig - one)) / two
    first = (
        D * D * (
            one / (Q(8, 1) * l0_lo)
            - k0 / (Q(8, 1) * l0_hi * l0_hi)
            - (one - two * k0 / l0_lo) / (two * (l0_hi + Q(4, 1)) * (l0_hi + Q(4, 1)))
        )
        + (Q(16, 1) * D / M_lo + Q(64, 1) / (M_lo * M_lo)) * (Q(1, 2) - k0 / l0_hi) / (l0_lo * l0_lo)
        + (D / (two * M_lo) + Q(8, 1) / (M_lo * M_lo)) * diag_c / (l0_lo ** 3)
    ) / (two * a)

    # 4. Second factor B (Sections 5-6, Eqs. (19)-(26))
    ah = a - Q(1, 2)
    rho_min = -Q(3, 1) / U - Q(1, 10) * eps
    rho_prime_max = Q(3, 1) / (U * U) + Q(1, 100) * eps
    if not (ah + rho_min > 0):
        raise ValueError("H_m >= 0 condition (a - 1/2 + rho_min > 0) violated")

    # Verify Eq. (22): (u^2 + u)/2 + 0.2*u <= 0.52*u^2 for u >= U
    if not (Q(1, 2) + Q(7, 10) / U <= Q(52, 100)):
        raise ValueError("Eq (22) prime-sum bound 0.52*u^2 failed")

    q_shift = two + c / two - two * lnt_hi - Q(2067, 1000)
    if not (q_shift > 0 and Q(1, 2) - q_shift / (U + h) > 0):
        raise ValueError("Q_r positivity failed")
    if not (one - Q(6, 1) * (two - B0) / (U + h) > 0):
        raise ValueError("P_r positivity failed")

    x = Poly({(1, 0): one})
    y = Poly({(0, 1): one})

    def moment(p_poly: Poly) -> Q:
        total = Q(0, 1)
        for (i, j), coef in p_poly.items():
            if j == 1:
                raise ValueError("not integrable")
            scale = one if j == 0 else one / (Q(j - 1, 1) * (U ** (j - 1)))
            total = total + coef * Q(factorial_int(i + 1), 2 ** (i + 2)) * scale
        return total

    def prime_moment(p_poly: Poly) -> Q:
        def b_fn(i: int) -> Q:
            val = Q(284, 100)
            if i:
                for k_i in range(i + 1):
                    val = val * (Q(k_i, 1) + Q(1, 3))
            return val

        def m_fn(j: int) -> Q:
            acc = Q(0, 1)
            for i in range(j + 1):
                acc = acc + Q(comb_int(j, i), 1) * b_fn(i) * b_fn(j - i)
            return acc

        return sum((coef * m_fn(i) for (i, j), coef in p_poly.items()), Q(0, 1))

    P = x**2 * (one + (Q(6, 1) * x - Q(12, 1)) * y)
    Pd = ((x + B0) ** 2 - x**2) * (one + Q(6, 1) * x.div_q(U)) + ((x + B0) ** 2) * (Q(6, 1) * B0 / U)
    Pr = ((x + B0) ** 2) * (one - Q(6, 1) * (two - B0) / (U + h) + Q(6, 1) * x.div_q(U))
    Pmax = ((x + B0) ** 2) * (one + Q(6, 1) * x.div_q(U))
    G_poly = Q(1, 2) + (x - q_shift) * y
    Gr = Q(1, 2) - q_shift / (U + h) + x.div_q(U)
    H_poly = ah + x.div_q(Q(4, 1))

    # Bound |(-0.5 + rho + x/4)*(ah + rho + x/4) + rho' - x/16| <= j0 + j1*x + x^2/16
    # Since rho in [rho_min, 0], (-0.5 + rho)*(ah + rho) is quadratic in rho with roots 0.5 and -ah;
    # on [rho_min, 0] it is negative, minimized in magnitude at endpoints.
    c_rho0 = -Q(1, 2) * ah
    c_rhom = (-Q(1, 2) + rho_min) * (ah + rho_min)
    j0 = max(abs(c_rho0) + rho_prime_max, abs(c_rhom) + rho_prime_max)
    # Coeff of x is ah/4 - 3/16 + rho/2, monotone in rho on [rho_min, 0]
    x_c0 = ah / Q(4, 1) - Q(3, 16)
    x_cm = x_c0 + rho_min / two
    j1 = max(abs(x_c0), abs(x_cm))
    J_poly = j0 + j1 * x + (x**2).div_q(Q(16, 1))

    unimodal_fac = (one + two * Q(16, 3) / (D * z0_lo)) ** 2
    fac = D * D * (t**4) * ((one + eps) ** 2) * unimodal_fac

    bulk = fac * moment(y**2 * P * G_poly * (H_poly - Q(3, 1) * y) ** 2)
    shift = fac * (Q(4, 1) / (U * U)) * moment(Pd * (Q(1, 2) + x.div_q(U)) * (H_poly**2))
    r_shift = max(Q(0, 1), ah - Q(3, 1) / (U + h))
    ramp = fac * (one / (U * U)) * moment(Pr * Gr * (Q(6, 5) / h + r_shift + x.div_q(Q(4, 1))))
    # Coeff of R' in H'_m is (a - 1 + 2*rho + x/2): magnitude <= max(|a - 1|, |a - 1 + 2*rho_min|) + x/2
    rp_c = max(abs(a - one), abs(a - one + two * rho_min))
    arch = fac * Q(12, 1000) * moment(
        Pmax * (
            (Q(24, 1) / (h**3) + Q(4, 1) * ((rp_c + x.div_q(two)) ** 2) * (Q(6, 5) / h)).div_q(U**3)
            + (two * (J_poly**2)).div_q(U**2)
        )
    )

    # J5: prime terms
    hm_c = ah + one / (Q(4, 1) * e_lo)
    prime_c = Q(4, 1) * Q(52, 100) * hm_c
    # z0_m43 >= z0_lo^(-4/3) <=> z0_m43^3 * z0_lo^4 >= 1
    lo_z, hi_z = 1, 10**12
    z0_4 = z0_lo ** 4
    while lo_z < hi_z:
        mid = (lo_z + hi_z) // 2
        if (Q(mid, 10**12) ** 3) * z0_4 >= one:
            hi_z = mid
        else:
            lo_z = mid + 1
    z0_m43 = Q(lo_z, 10**12)
    assert (z0_m43 ** 3) * z0_4 >= one

    arith = (
        prime_c * ((one + eps) ** 2) * (t**4) * Q(152, 100) * z0_m43 / U
        * prime_moment(Pmax * (one + Q(3, 1) * H_poly))
    )

    # J6: conductor-1 pole term
    # sum_{d>=1} e^{-x} P_*(x) <= (z/2 + 1) * sum_j c_j * j! <= C_pole * z
    # where C_pole = (1/2 + 1/z0_lo) * sum_j c_j * j!
    c_pole_sum = sum((coef * Q(factorial_int(i), 1) for (i, _), coef in Pmax.items()), Q(0, 1))
    C_pole = (Q(1, 2) + one / z0_lo) * c_pole_sum
    triv_c = (a * a - Q(1, 4)) / Q(4, 1)
    triv = triv_c * ((one + eps) ** 2) * (t**4) / (U * U) * Q(4, 1) * C_pole / z0_lo

    second = bulk + shift + ramp + arch + arith + triv

    rad = ((Q(8, 1) * delta * F0) ** 2) * first * second
    # Outward-rounded integer sqrt at scale 10^16
    scale = 10**16
    rad_scaled_ceil = (rad.numerator * (scale * scale) + rad.denominator - 1) // rad.denominator
    zeros = Q(isqrt_ceil(rad_scaled_ceil), scale)
    assert zeros * zeros >= rad

    upper = B_REM_BOUND + pole + zeros
    if not (upper < target_ub):
        raise ValueError(
            f"Upper bound {fmt_dec(upper, 10)} failed target {fmt_dec(target_ub, 10)}"
        )

    return {
        "B_rem": fmt_dec(B_REM_BOUND, 10),
        "c": str(c),
        "U": fmt_dec(U, 8),
        "eps": fmt_dec(eps, 8),
        "pole": fmt_dec(pole, 10),
        "first_A": fmt_dec(first, 12),
        "second_B": fmt_dec(second, 12),
        "zeros": fmt_dec(zeros, 10),
        "upper_bound_10d": fmt_dec(upper, 10),
        "bound_certified": f"C_81a < {fmt_dec(target_ub, 6)}",
    }


def main() -> None:
    t0 = time.monotonic()
    res = verify_c81a()

    controls = {}

    # NC1: Overtight target below certified upper bound
    try:
        verify_c81a(target_ub=Q(2076290, 10**6))
        raise AssertionError("NC1 unexpectedly passed")
    except ValueError as e:
        controls["NC1_overtight_target"] = f"REFUSED: {e}"

    # NC2: Violate H_m >= 0 (a too close to 1/2)
    try:
        verify_c81a(a=Q(55, 100))
        raise AssertionError("NC2 unexpectedly passed")
    except ValueError as e:
        controls["NC2_Hm_negativity"] = f"REFUSED: {e}"

    # NC3: Violate 1/t >= 4 condition
    try:
        verify_c81a(t=Q(30, 100))
        raise AssertionError("NC3 unexpectedly passed")
    except ValueError as e:
        controls["NC3_t_too_large"] = f"REFUSED: {e}"

    # NC4: Violate z0 >= 6440 (t too small)
    try:
        verify_c81a(t=Q(12, 100))
        raise AssertionError("NC4 unexpectedly passed")
    except ValueError as e:
        controls["NC4_z0_below_6440"] = f"REFUSED: {e}"

    # NC5: Gu's original (t=0.25, a=0.58, B0=0.40) cannot meet our sharpened target
    try:
        verify_c81a(t=Q(25, 100), a=Q(58, 100), B0=Q(40, 100))
        raise AssertionError("NC5 unexpectedly passed")
    except ValueError as e:
        controls["NC5_gu_params_above_target"] = f"REFUSED: {e}"

    # NC6: Corrupt B0 upward (breaks target)
    try:
        verify_c81a(B0=Q(60, 100))
        raise AssertionError("NC6 unexpectedly passed")
    except ValueError as e:
        controls["NC6_corrupt_B0_above_target"] = f"REFUSED: {e}"

    assert len(controls) == 6
    elapsed_ms = int((time.monotonic() - t0) * 1000)

    receipt = {
        "constant": "C_81a",
        "status": "CERTIFIED_PASS",
        "parameters": {
            "t": str(OPT_T),
            "a": str(OPT_A),
            "B0": str(OPT_B0),
        },
        "result": res,
        "negative_controls_refused": len(controls),
        "negative_controls": controls,
        "runtime_arch": platform.machine(),
        "runtime_os": platform.system(),
        "python_version": platform.python_version(),
        "elapsed_ms": elapsed_ms,
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
