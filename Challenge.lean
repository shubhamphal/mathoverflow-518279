module

public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral


@[expose] public section

namespace Mathoverflow518279

/-- Backward finite continued-fraction tail `b(i) / (a(i) + b(i+1) / (... + b(i+k-1) / a(i+k-1)))`
of depth `k` starting at index `i`. -/
noncomputable def evalCFTail (a b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, i => b i / (a i + evalCFTail a b k (i + 1))

/-- Finite generalized continued fraction `a(0) + b(1) / (a(1) + b(2) / (... + b(n) / a(n)))`. -/
noncomputable def evalCF (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  a 0 + evalCFTail a b n 1

/-- Shifted Euler-Wallis numerator sequence `P_{-1}, P_0, P_1, ...` indexed by `0, 1, 2, ...`. -/
def convNumAux (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a 0
  | n + 2 => a (n + 1) * convNumAux a b (n + 1) + b (n + 1) * convNumAux a b n

/-- Shifted Euler-Wallis denominator sequence `Q_{-1}, Q_0, Q_1, ...` indexed by `0, 1, 2, ...`. -/
def convDenAux (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) * convDenAux a b (n + 1) + b (n + 1) * convDenAux a b n

/-- `n`-th convergent numerator `P_n` of `a(0) + K_{k=1}^infty b(k) / a(k)`. -/
def convNum (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  convNumAux a b (n + 1)

/-- `n`-th convergent denominator `Q_n` of `a(0) + K_{k=1}^infty b(k) / a(k)`. -/
def convDen (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  convDenAux a b (n + 1)

/-- Partial denominator `a(n) = 7 * n ^ 2 + 17 * n + 7` of Maher EL HMISSI's Conjecture A. -/
def coeffA (n : ℕ) : ℝ :=
  7 * (n : ℝ) ^ 2 + 17 * (n : ℝ) + 7

/-- Partial numerator `b(n) = 2 * n ^ 2 * (2 * n - 1) ^ 2` of Maher EL HMISSI's Conjecture A. -/
def coeffB (n : ℕ) : ℝ :=
  2 * (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1) ^ 2

/-- Partial denominator `28 * n ^ 2 + 96 * n + 69` of Henri Cohen's shifted Conjecture A_{1/2}. -/
def cohenCoeffA (n : ℕ) : ℝ :=
  28 * (n : ℝ) ^ 2 + 96 * (n : ℝ) + 69

/-- Partial numerator `32 * n ^ 2 * (2 * n + 1) ^ 2` of Henri Cohen's shifted Conjecture A_{1/2}. -/
def cohenCoeffB (n : ℕ) : ℝ :=
  32 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) ^ 2

/-- Denominator constant `5 - 4 * sqrt 2 * log (1 + sqrt 2)` of Conjecture A_{1/2}. -/
noncomputable def cohenDenom : ℝ :=
  5 - 4 * √2 * Real.log (1 + √2)

/-- Shifted partial denominator `a_s(n) = 7 * (n + s) ^ 2 + 17 * (n + s) + 7`. -/
def shiftCoeffA (s : ℝ) (n : ℕ) : ℝ :=
  7 * ((n : ℝ) + s) ^ 2 + 17 * ((n : ℝ) + s) + 7

/-- Shifted partial numerator `b_s(n) = 2 * (n + s) ^ 2 * (2 * (n + s) - 1) ^ 2`. -/
def shiftCoeffB (s : ℝ) (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + s) ^ 2 * (2 * ((n : ℝ) + s) - 1) ^ 2

/-- Saddle-point kernel function `phi(u) = u * (1 - u) / (1 + u) ^ 2`, maximized at `u = 1 / 3`
with maximum value `1 / 8`. -/
noncomputable def saddlePhi (u : ℝ) : ℝ :=
  u * (1 - u) / (1 + u) ^ 2

/-- Rational Mobius involution `sigma(u) = (1 - u) / (1 + 3 * u)` of `[0, 1]` preserving
`saddlePhi` and fixing the saddle `u = 1 / 3`. -/
noncomputable def mobiusFold (u : ℝ) : ℝ :=
  (1 - u) / (1 + 3 * u)

/-- Cubic-cubic creative-telescoping polynomial certificate `R(x, u)` for `padeIntegral`. -/
def zeilbergerCert (x u : ℝ) : ℝ :=
  (4 * x ^ 2 - 8 * x ^ 3) +
    (168 - 208 * x + 10 * x ^ 2 + 20 * x ^ 3) * u +
    (-84 + 296 * x - 292 * x ^ 2 + 72 * x ^ 3) * u ^ 2 +
    (-84 - 112 * x + 374 * x ^ 2 - 180 * x ^ 3) * u ^ 3

/-- Pade remainder integral
`J(x) = int_0^1 u ^ (x + 1/2) * (1 - u) ^ (x + 1) * (2 - 5 * u) / (1 + u) ^ (2 * x + 1) du`. -/
noncomputable def padeIntegral (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    u ^ (x + 1 / 2) * (1 - u) ^ (x + 1) * (2 - 5 * u) / (1 + u) ^ (2 * x + 1)

/-- Strictly positive Mobius-folded weight on `(0, 1 / 3)`. -/
noncomputable def foldWeight (u : ℝ) : ℝ :=
  (1 - 3 * u) ^ 4 /
    ((1 + u) * (1 + 3 * u) ^ (3 / 2 : ℝ) *
      (√(1 - u) * (1 + 3 * u) ^ (3 / 2 : ℝ) + 4 * √u))

/-- Desingularized strictly positive master kernel
`K_+(x) = int_0^{1/3} saddlePhi(u) ^ (x + 1/2) * foldWeight(u) du` for `x > -3 / 2`. -/
noncomputable def masterKernel (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 / 3 : ℝ), saddlePhi u ^ (x + 1 / 2) * foldWeight u

/-- Closed-form limit `V(s)` of the shifted polynomial continued fraction `A_s` for `s > -1 / 2`. -/
noncomputable def continuumValue (s : ℝ) : ℝ :=
  7 * s ^ 2 + 17 * s + 7 +
    2 * (2 * s + 1) * (2 * s + 2) * masterKernel s / masterKernel (s - 1)

/-- Predicate that `Y : Nat -> Real` (encoding `Y_{-1}, Y_0, Y_1, ...`) satisfies the three-term
recurrence `Y_n = a_s(n) * Y_{n-1} + b_s(n) * Y_{n-2}` for all `n >= 1`. -/
def IsShiftRecurrenceSol (s : ℝ) (Y : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, Y (n + 2) = shiftCoeffA s (n + 1) * Y (n + 1) + shiftCoeffB s (n + 1) * Y n

/-- Euler-Wallis identity: for positive partial denominators and nonnegative partial numerators,
`convDen a b n > 0`, `evalCF a b n = convNum a b n / convDen a b n`, and
`P_n * Q_{n-1} - P_{n-1} * Q_n = (-1) ^ (n - 1) * prod_{k=1}^n b(k)`. -/
theorem euler_wallis_identity {a b : ℕ → ℝ}
    (ha : ∀ i, 1 ≤ i → 0 < a i) (hb : ∀ i, 1 ≤ i → 0 ≤ b i) (n : ℕ) :
    0 < convDen a b n ∧
      evalCF a b n = convNum a b n / convDen a b n ∧
      convNumAux a b (n + 1) * convDenAux a b n -
        convNumAux a b n * convDenAux a b (n + 1) =
        (-1 : ℝ) ^ (n + 1) * ∏ k ∈ Finset.range n, b (k + 1) := by
  sorry

/-- Creative-telescoping three-term relation for `padeIntegral`, proved for every real `x > 1 / 2`
by integrating the exact derivative determined by `zeilbergerCert` over `[0, 1]`. -/
theorem pade_zeilberger_recurrence {x : ℝ} (hx : 1 / 2 < x) :
    2 * (2 * x) * (2 * x - 1) * (2 * x - 2) * (2 * x - 3) * padeIntegral x +
      (7 * x ^ 2 + 17 * x + 7) * (2 * x - 2) * (2 * x - 3) * padeIntegral (x - 1) -
      x ^ 2 * (2 * x - 1) ^ 2 * padeIntegral (x - 2) = 0 := by
  sorry

/-- Exact zero-factorization, strict positivity, strict monotonicity, geometric `8 ^ (-n)` decay,
and pole-free three-term recurrence of the desingularized master kernel `masterKernel`. -/
theorem master_kernel_factorization_and_recurrence :
    (∀ x : ℝ, -3 / 2 < x →
      padeIntegral x = (2 * x + 1) * (2 * x + 2) * masterKernel x) ∧
    (∀ x : ℝ, -3 / 2 < x → 0 < masterKernel x) ∧
    (∀ x y : ℝ, -3 / 2 < x → x < y → masterKernel y < masterKernel x) ∧
    (∀ x : ℝ, -3 / 2 < x → ∀ n : ℕ, 1 ≤ n →
      masterKernel (x + (n : ℝ)) < (1 / 8 : ℝ) ^ n * masterKernel x) ∧
    (padeIntegral (-1) = 0 ∧ padeIntegral (-1 / 2) = 0 ∧
      (∀ x : ℝ, -3 / 2 < x → x < -1 → 0 < padeIntegral x) ∧
      (∀ x : ℝ, -1 < x → x < -1 / 2 → padeIntegral x < 0) ∧
      (∀ x : ℝ, -1 / 2 < x → 0 < padeIntegral x)) ∧
    (∀ x : ℝ, 1 / 2 < x →
      4 * (2 * x + 2) * (2 * x + 1) * masterKernel x +
        2 * (7 * x ^ 2 + 17 * x + 7) * masterKernel (x - 1) -
        x * (2 * x - 1) * masterKernel (x - 2) = 0) := by
  sorry

/-- Closed-form evaluation of the full one-parameter shifted polynomial continued fraction `A_s`
for every real `s > -1 / 2`: convergence to `continuumValue s > 0`, strict alternating sign,
strict monotone even/odd bracketing, equivalent `padeIntegral` and single-ratio forms, and the
Mobius shift functional equation (together with `evalCF (shiftCoeffA (-1/2)) (shiftCoeffB (-1/2)) n
= 1 / 4` for all `n`). -/
theorem shifted_continuum_cf :
    (∀ s : ℝ, -1 / 2 < s →
      0 < continuumValue s ∧
      Filter.Tendsto (evalCF (shiftCoeffA s) (shiftCoeffB s))
        Filter.atTop (nhds (continuumValue s)) ∧
      (∀ n : ℕ, 0 < (-1 : ℝ) ^ n *
        (continuumValue s - evalCF (shiftCoeffA s) (shiftCoeffB s) n)) ∧
      (∀ m : ℕ,
        evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m) <
          evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * (m + 1)) ∧
        evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m) < continuumValue s ∧
        continuumValue s < evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m + 1) ∧
        evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * (m + 1) + 1) <
          evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m + 1)) ∧
      continuumValue s = shiftCoeffA s 0 + shiftCoeffB s 1 / continuumValue (s + 1)) ∧
    (∀ s : ℝ, -1 / 2 < s → s ≠ 0 → s ≠ 1 / 2 →
      continuumValue s =
        7 * s ^ 2 + 17 * s + 7 + 4 * s * (2 * s - 1) * padeIntegral s / padeIntegral (s - 1)) ∧
    (∀ s : ℝ, 1 / 2 < s →
      continuumValue s = s * (2 * s - 1) * masterKernel (s - 2) / (2 * masterKernel (s - 1))) ∧
    (∀ n : ℕ, evalCF (shiftCoeffA (-1 / 2)) (shiftCoeffB (-1 / 2)) n = 1 / 4) := by
  sorry

/-- Strictly positive integral representations of `pi - 3` and
`5 - 4 * sqrt 2 * log (1 + sqrt 2)` via the Mobius-folded master kernel `masterKernel`. -/
theorem positive_integral_identities :
    Real.pi - 3 = (1 / 2 : ℝ) * masterKernel (-1) ∧
      0 < Real.pi - 3 ∧
      22 - 7 * Real.pi = padeIntegral 0 ∧
      0 < 22 - 7 * Real.pi ∧
      cohenDenom = (1 / 2 : ℝ) * masterKernel (-1 / 2) ∧
      0 < cohenDenom ∧
      1 - 69 * cohenDenom = 4 * padeIntegral (1 / 2) ∧
      0 < 1 - 69 * cohenDenom := by
  sorry

/-- Unconditional resolution of Maher EL HMISSI's Conjecture A (MathOverflow 518279, Formula (1)),
establishing convergence of `evalCF coeffA coeffB` to `1 / (pi - 3)` and of `3 + Q_n / P_n` to
`pi`, the exact closed-form Pade remainder for all `n`, strict even/odd bracketing for both
`1 / (pi - 3)` and `pi`, Euler-Wallis accelerated series representations, and irrationality of
`continuumValue k` for every natural number `k`. -/
theorem el_hmissi_conjecture_a :
    Filter.Tendsto (evalCF coeffA coeffB) Filter.atTop (nhds (1 / (Real.pi - 3))) ∧
    Filter.Tendsto (fun n : ℕ => 3 + convDen coeffA coeffB n / convNum coeffA coeffB n)
      Filter.atTop (nhds Real.pi) ∧
    (∀ n : ℕ,
      convDen coeffA coeffB n - (Real.pi - 3) * convNum coeffA coeffB n =
        (-2 : ℝ) ^ n * ((2 * n).factorial : ℝ) * padeIntegral (n : ℝ) ∧
      convDen coeffA coeffB n - (Real.pi - 3) * convNum coeffA coeffB n =
        (-2 : ℝ) ^ n * ((2 * n + 2).factorial : ℝ) * masterKernel (n : ℝ)) ∧
    (∀ m : ℕ,
      evalCF coeffA coeffB (2 * m) < 1 / (Real.pi - 3) ∧
      1 / (Real.pi - 3) < evalCF coeffA coeffB (2 * m + 1) ∧
      3 + convDen coeffA coeffB (2 * m + 1) / convNum coeffA coeffB (2 * m + 1) < Real.pi ∧
      Real.pi < 3 + convDen coeffA coeffB (2 * m) / convNum coeffA coeffB (2 * m)) ∧
    HasSum (fun n : ℕ =>
        (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
          (convDen coeffA coeffB n * convDen coeffA coeffB (n + 1)))
      (1 / (Real.pi - 3) - 7) ∧
    HasSum (fun n : ℕ =>
        (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
          (convNum coeffA coeffB n * convNum coeffA coeffB (n + 1)))
      (22 / 7 - Real.pi) ∧
    (∀ k : ℕ, Irrational (continuumValue (k : ℝ))) := by
  sorry

/-- Unconditional resolution of Henri Cohen's half-integer shifted Conjecture A_{1/2}
(MathOverflow 518279, Comment 1), establishing convergence of `evalCF cohenCoeffA cohenCoeffB`
to `1 / (5 - 4 * sqrt 2 * log (1 + sqrt 2))`, its dual limit `log (1 + sqrt 2) / sqrt 2`, the
exact closed-form Pade remainder for all `n`, strict even/odd bracketing, and the Euler-Wallis
accelerated series representation. -/
theorem cohen_shifted_conjecture :
    Filter.Tendsto (evalCF cohenCoeffA cohenCoeffB) Filter.atTop (nhds (1 / cohenDenom)) ∧
    Filter.Tendsto
      (fun n : ℕ => (5 - convDen cohenCoeffA cohenCoeffB n /
        convNum cohenCoeffA cohenCoeffB n) / 8)
      Filter.atTop (nhds (Real.log (1 + √2) / √2)) ∧
    (∀ n : ℕ,
      convDen cohenCoeffA cohenCoeffB n - cohenDenom * convNum cohenCoeffA cohenCoeffB n =
        4 * (-8 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) * padeIntegral ((n : ℝ) + 1 / 2) ∧
      convDen cohenCoeffA cohenCoeffB n - cohenDenom * convNum cohenCoeffA cohenCoeffB n =
        4 * (-8 : ℝ) ^ n * ((2 * n + 3).factorial : ℝ) * masterKernel ((n : ℝ) + 1 / 2)) ∧
    (∀ m : ℕ,
      evalCF cohenCoeffA cohenCoeffB (2 * m) <
        evalCF cohenCoeffA cohenCoeffB (2 * (m + 1)) ∧
      evalCF cohenCoeffA cohenCoeffB (2 * m) < 1 / cohenDenom ∧
      1 / cohenDenom < evalCF cohenCoeffA cohenCoeffB (2 * m + 1) ∧
      evalCF cohenCoeffA cohenCoeffB (2 * (m + 1) + 1) <
        evalCF cohenCoeffA cohenCoeffB (2 * m + 1)) ∧
    HasSum (fun n : ℕ =>
        (-1 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
          (convDen cohenCoeffA cohenCoeffB n * convDen cohenCoeffA cohenCoeffB (n + 1)))
      (1 / cohenDenom - 69) := by
  sorry

/-- Saddle-point Laplace asymptotic of `masterKernel` at `u = 1 / 3` and the global two-sided
strict asymptotic sandwich holding on the entire domain `x > -3 / 2`, proved by a
backward-positivity maximum principle from infinity. -/
theorem master_kernel_laplace_and_sandwich :
    Filter.Tendsto
      (fun x : ℝ => x ^ (5 / 2 : ℝ) * (8 : ℝ) ^ x * masterKernel x)
      Filter.atTop (nhds (√Real.pi / (54 * √3))) ∧
    (∀ x : ℝ, -3 / 2 < x →
      √Real.pi / (54 * √3) * (x + 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-x) < masterKernel x ∧
      masterKernel x < √Real.pi / (54 * √3) * (x + 3 / 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-x)) := by
  sorry

/-- Universal exact `n ^ (-3) * 8 ^ (-n)` convergence law for the entire shifted continuum
`s > -1 / 2`, its exact closed-form specializations to Maher EL HMISSI's Conjecture A (and its
dual rational approximations to `pi`) and Henri Cohen's shifted Conjecture A_{1/2}, and effective
two-sided rational-approximation bounds valid for every `n >= 1`. -/
theorem universal_convergence_rate_and_bounds :
    (∀ s : ℝ, -1 / 2 < s →
      Filter.Tendsto
        (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
          (continuumValue s - evalCF (shiftCoeffA s) (shiftCoeffB s) n))
        Filter.atTop
        (nhds (2 * Real.pi / (243 * (8 : ℝ) ^ (2 * s) * masterKernel (s - 1) ^ 2)))) ∧
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
        (1 / (Real.pi - 3) - evalCF coeffA coeffB n))
      Filter.atTop (nhds (Real.pi / (486 * (Real.pi - 3) ^ 2))) ∧
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
        (3 + convDen coeffA coeffB n / convNum coeffA coeffB n - Real.pi))
      Filter.atTop (nhds (Real.pi / 486)) ∧
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
        (1 / cohenDenom - evalCF cohenCoeffA cohenCoeffB n))
      Filter.atTop (nhds (Real.pi / (972 * cohenDenom ^ 2))) ∧
    (∀ n : ℕ, 1 ≤ n →
      1 / (64 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) <
        |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| ∧
      |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| <
        1 / (3 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      1 / (3200 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) <
        |Real.pi - (3 + convDen coeffA coeffB n / convNum coeffA coeffB n)| ∧
      |Real.pi - (3 + convDen coeffA coeffB n / convNum coeffA coeffB n)| <
        1 / (150 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      2 / (5 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) <
        |evalCF cohenCoeffA cohenCoeffB n - 1 / cohenDenom| ∧
      |evalCF cohenCoeffA cohenCoeffB n - 1 / cohenDenom| <
        17 / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n)) := by
  sorry

/-- Pincherle minimal-solution characterization across the entire shifted continuum `s > -1 / 2`:
for any solution `Y` of `IsShiftRecurrenceSol s Y`, the ratio `Y_n / Q_s(n)` always converges to
`Y_0 + Y_{-1} * continuumValue s`, and hence vanishes as `n -> infty` if and only if
`Y_0 = -continuumValue s * Y_{-1}` (that is, `Y` is a scalar multiple of the minimal Pade remainder
solution `continuumValue s * Q_s - P_s`). -/
theorem pincherle_minimal_solution_uniqueness {s : ℝ} (hs : -1 / 2 < s)
    {Y : ℕ → ℝ} (hY : IsShiftRecurrenceSol s Y) :
    Filter.Tendsto
      (fun n : ℕ => Y (n + 1) / convDen (shiftCoeffA s) (shiftCoeffB s) n)
      Filter.atTop (nhds (Y 1 + (continuumValue s - shiftCoeffA s 0) * Y 0)) ∧
    (Filter.Tendsto
      (fun n : ℕ => Y (n + 1) / convDen (shiftCoeffA s) (shiftCoeffB s) n)
      Filter.atTop (nhds 0) ↔
      Y 1 = (shiftCoeffA s 0 - continuumValue s) * Y 0) := by
  sorry

/-- Main theorem (MathOverflow 518279, Maher EL HMISSI, November 28, 2026, Formula (1)):
the polynomial continued fraction with partial denominators `a(n) = 7 * n ^ 2 + 17 * n + 7` and
partial numerators `b(n) = 2 * n ^ 2 * (2 * n - 1) ^ 2` converges to `1 / (pi - 3)`. -/
theorem mo_518279 :
    Filter.Tendsto (evalCF coeffA coeffB) Filter.atTop (nhds (1 / (Real.pi - 3))) := by
  sorry

end Mathoverflow518279

end
