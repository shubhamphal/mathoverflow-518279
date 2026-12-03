# Polynomial Continued Fractions for $1/(\pi - 3)$, $1/(5 - 4\sqrt{2}\log(1 + \sqrt{2}))$, and Their Shifted Continuum (MathOverflow 518279)

This repository contains a complete, self-contained Lean 4 / Mathlib formalization unconditionally resolving the open polynomial continued fraction conjecture (Formula (1)) posed by Maher EL HMISSI in [MathOverflow question 518279](https://mathoverflow.net/questions/518279) (November 28, 2026) and the half-integer shifted conjecture proposed by Henri Cohen in the comments on the same question, together with the companion 18-page AMS paper in [`paper/mathoverflow_518279.pdf`](paper/mathoverflow_518279.pdf) ([LaTeX source](paper/mathoverflow_518279.tex)).

## Main Results

For every real shift parameter $s > -1/2$, set $a_s(n) = 7(n + s)^2 + 17(n + s) + 7$ and $b_s(n) = 2(n + s)^2(2(n + s) - 1)^2$, and write $\mathrm{CF}_n(a, b) = a(0) + \mathbf{K}_{k=1}^{n} b(k)/a(k) = P_n / Q_n$:

1. **Creative telescoping and Mobius saddle-fold desingularization** (`pade_zeilberger_recurrence`, `master_kernel_factorization_and_recurrence`): an explicit cubic-cubic polynomial certificate establishes the order-two recurrence for $J(x) = \int_0^1 u^{x+1/2}(1-u)^{x+1}(2-5u)(1+u)^{-(2x+1)}\,du$, and double integration by parts followed by folding under $\sigma(u) = (1 - u)/(1 + 3u)$ isolates both simple zeros as $J(x) = (2x + 1)(2x + 2)K_+(x)$, where $K_+(x) = \int_0^{1/3} \phi(u)^{x+1/2} w(u)\,du > 0$ satisfies a pole-free three-term recurrence for all $x > 1/2$.
2. **Real-shifted continuum and Pincherle uniqueness** (`euler_wallis_identity`, `shifted_continuum_cf`, `pincherle_minimal_solution_uniqueness`): for every $s > -1/2$, $\mathrm{CF}_n(a_s, b_s)$ converges with strict alternating bracketing to $V(s) = 7s^2 + 17s + 7 + 2(2s + 1)(2s + 2)K_+(s)/K_+(s - 1)$ (with boundary value $\mathrm{CF}_n(a_{-1/2}, b_{-1/2}) = 1/4$), and $K_+(n + s)$ spans the unique one-dimensional space of Pincherle minimal solutions.
3. **Resolution of Maher EL HMISSI's Conjecture A and Henri Cohen's shifted conjecture** (`positive_integral_identities`, `el_hmissi_conjecture_a`, `cohen_shifted_conjecture`, `mo_518279`): specializing $s = 0$ and $s = 1/2$ yields strictly positive integral formulas $\pi - 3 = \frac{1}{2}K_+(-1)$ and $W_C := 5 - 4\sqrt{2}\log(1 + \sqrt{2}) = \frac{1}{2}K_+(-1/2)$, proves $7 + \mathbf{K}_{n=1}^{\infty} \frac{2n^2(2n - 1)^2}{7n^2 + 17n + 7} = \frac{1}{\pi - 3}$ and $69 + \mathbf{K}_{n=1}^{\infty} \frac{32n^2(2n + 1)^2}{28n^2 + 96n + 69} = \frac{1}{W_C}$ (hence $\frac{1}{8}(5 - Q_{C,n}/P_{C,n}) \to \frac{\log(1 + \sqrt{2})}{\sqrt{2}}$), exact Pade remainders, absolutely convergent Euler-Wallis series, and irrationality of $V(k)$ for all $k \in \mathbb{N}$.
4. **Global kernel sandwich, universal $n^{-3} 8^{-n}$ rate, and effective bounds** (`master_kernel_laplace_and_sandwich`, `universal_convergence_rate_and_bounds`): $x^{5/2} 8^x K_+(x) \to \frac{\sqrt{\pi}}{54\sqrt{3}}$, $\frac{\sqrt{\pi}}{54\sqrt{3}}(x + 2)^{-5/2} 8^{-x} < K_+(x) < \frac{\sqrt{\pi}}{54\sqrt{3}}(x + 3/2)^{-5/2} 8^{-x}$ for all $x > -3/2$, $n^3 8^n (-1)^n (V(s) - \mathrm{CF}_n(a_s, b_s)) \to \frac{2\pi}{243 \cdot 8^{2s} K_+(s - 1)^2}$ for all $s > -1/2$, and six strict two-sided rational-approximation bounds hold for every integer $n \ge 1$.

## Repository Layout

- `Mathoverflow518279.lean` (5,303 lines): Complete, self-contained formalization (namespace `Mathoverflow518279`, 21 public definitions and 11 exported theorems, 2 Mathlib imports) with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (329 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all 11 exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_518279.tex`, `paper/mathoverflow_518279.pdf`: Self-contained 18-page AMS paper aligned declaration-by-declaration with `Mathoverflow518279.lean`.
- `formalization.yaml`: Machine-readable project and theorem-alignment metadata (`v0.4` schema).

## Building and Verification

Using [elan](https://github.com/leanprover/elan) with the pinned toolchain in `lean-toolchain` (`leanprover/lean4:v4.35.0-rc2`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License, Version 2.0](LICENSE).
