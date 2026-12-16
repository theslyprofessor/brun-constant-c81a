# Brun's Constant Upper Bound ($C_{81a} < 2.076299$)

Self-contained zero-float pure-rational verifier certifying an improved upper bound on Brun's constant (Tao's constant $C_{81a}$, on the same ERH / `[OAI26e]` basis as `[Gu2026]`):

$$C_{81a} < \frac{2076299}{10^6} = 2.076299.$$

This improves on `[Gu2026]` ($< 2.076423^*$, certified $2.076422014$) by more than $1.23 \times 10^{-4}$ while keeping the exact same cutoff $V = 43.399$, ramp width $h = 0.35$, and Chaffin finite prefix bound $B_{\mathrm{rem}} \le 184158884967281558953693 / 10^{23}$ from Equation (7) of `[Gu2026]`. The improvement comes from jointly optimizing the three free analytic parameters $(t, a, B_0) = (24/100, 57/100, 25/100)$ together with exact rational enclosures of $c$, $\epsilon$, $\psi(\sigma/2)$, and the unimodal/pole constants.

## Reproduce

```bash
python3 -W error verify_c81a.py
```

Uses 100% exact `fractions.Fraction` and integer `isqrt` arithmetic (zero floats, zero `math` imports, pure Python stdlib), verifies every inequality in Sections 1-7, and refuses 6/6 planted-error negative controls.
