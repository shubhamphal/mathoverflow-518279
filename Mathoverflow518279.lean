module

public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Polynomial Continued Fractions for `1 / (pi - 3)`,
# `1 / (5 - 4 * sqrt 2 * log (1 + sqrt 2))`, and Their Shifted Continuum

We resolve the open polynomial continued fraction conjecture (Formula (1), Conjecture A) posed
by Maher EL HMISSI (MathOverflow 518279, November 28, 2026), together with the half-integer
shifted conjecture (Conjecture A_{1/2}) proposed by Henri Cohen in the comments on the same
question, by embedding both into a closed-form one-parameter shifted continuum `s > -1 / 2`:

1. Creative telescoping via a cubic-cubic polynomial certificate establishes the order-two
   differential-difference identity for the Pade integral `padeIntegral`.
2. Double integration by parts combined with folding along the saddle-preserving rational Mobius
   involution `mobiusFold u = (1 - u) / (1 + 3 * u)` factors out the two simple zeros
   `x = -1` and `x = -1 / 2`, yielding the strictly positive desingularized master kernel
   `masterKernel`, its pole-free three-term recurrence for all `x > 1 / 2`, and strictly
   positive integral representations for `pi - 3` and `5 - 4 * sqrt 2 * log (1 + sqrt 2)`.
3. For every real shift `s > -1 / 2`, the continued fraction with partial denominators
   `7 * (n + s) ^ 2 + 17 * (n + s) + 7` and partial numerators
   `2 * (n + s) ^ 2 * (2 * (n + s) - 1) ^ 2` converges with strict alternating even/odd
   bracketing to `continuumValue s`.
4. Specializing to `s = 0` proves Maher EL HMISSI's Conjecture A (`1 / (pi - 3)`), its dual
   rational approximation scheme for `pi`, Euler-Wallis accelerated series, and irrationality of
   all integer-shifted values `continuumValue k` (`k : Nat`).
5. Specializing to `s = 1 / 2` proves Henri Cohen's shifted Conjecture A_{1/2}
   (`1 / (5 - 4 * sqrt 2 * log (1 + sqrt 2))`), its dual limit `log (1 + sqrt 2) / sqrt 2`,
   exact Pade remainders, strict alternating bracketing, and Euler-Wallis series.
6. Laplace asymptotics at the saddle `u = 1 / 3`, a backward-positivity maximum principle from
   infinity, and Stirling-free Wronskian telescoping yield the global two-sided asymptotic
   sandwich for `masterKernel`, the exact `n ^ (-3) * 8 ^ (-n)` convergence constant for every
   real `s > -1 / 2`, effective two-sided all-`n` rational-approximation bounds for both
   Conjecture A and Conjecture A_{1/2}, and the Pincherle minimal-solution characterization.
-/

@[expose] public section

namespace Mathoverflow518279

/-! ## Public definitions -/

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

/-! ## Section 1: Generalized continued-fraction and Euler-Wallis algebra -/

private theorem evalCFTail_nonneg {a b : ℕ → ℝ}
    (ha : ∀ i, 1 ≤ i → 0 < a i) (hb : ∀ i, 1 ≤ i → 0 ≤ b i) :
    ∀ k i, 1 ≤ i → 0 ≤ evalCFTail a b k i
  | 0, _, _ => le_rfl
  | k + 1, i, hi => by
    simp only [evalCFTail]
    have hrec := evalCFTail_nonneg ha hb k (i + 1) (by omega)
    exact div_nonneg (hb i hi) (by linarith [ha i hi])

private theorem convDenAux_pos {a b : ℕ → ℝ}
    (ha : ∀ i, 1 ≤ i → 0 < a i) (hb : ∀ i, 1 ≤ i → 0 ≤ b i) :
    ∀ n : ℕ, 0 < convDenAux a b (n + 1)
  | 0 => by simp [convDenAux]
  | 1 => by
    simp only [convDenAux, mul_one, mul_zero, add_zero]
    exact ha 1 le_rfl
  | n + 2 => by
    simp only [convDenAux]
    have h1 := convDenAux_pos ha hb (n + 1)
    have h0 := convDenAux_pos ha hb n
    have ha' := ha (n + 2) (by omega)
    have hb' := hb (n + 2) (by omega)
    exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb' (le_of_lt h0))

private theorem evalCF_eq_conv_ratio_aux {a b : ℕ → ℝ}
    (ha : ∀ i, 1 ≤ i → 0 < a i) (hb : ∀ i, 1 ≤ i → 0 ≤ b i) :
    ∀ (k n : ℕ),
      (convNumAux a b (n + 1) + evalCFTail a b k (n + 1) * convNumAux a b n) /
        (convDenAux a b (n + 1) + evalCFTail a b k (n + 1) * convDenAux a b n) =
        convNum a b (n + k) / convDen a b (n + k)
  | 0, n => by simp [evalCFTail, convNum, convDen]
  | k + 1, n => by
    have ht : 0 ≤ evalCFTail a b k (n + 2) := evalCFTail_nonneg ha hb k (n + 2) (by omega)
    have han : 0 < a (n + 1) := ha (n + 1) (by omega)
    have hden : a (n + 1) + evalCFTail a b k (n + 2) ≠ 0 := ne_of_gt (by linarith)
    have hq1 : 0 < convDenAux a b (n + 1) := convDenAux_pos ha hb n
    have hq0 : 0 ≤ convDenAux a b n := by
      cases n with
      | zero => simp [convDenAux]
      | succ m => exact le_of_lt (convDenAux_pos ha hb m)
    have hq2 : 0 < convDenAux a b (n + 2) := convDenAux_pos ha hb (n + 1)
    have hstep := evalCF_eq_conv_ratio_aux ha hb k (n + 1)
    have hidx : n + 1 + k = n + (k + 1) := by omega
    rw [hidx] at hstep
    rw [← hstep]
    simp only [evalCFTail, convNumAux, convDenAux]
    have hD1 : convDenAux a b (n + 1) +
        b (n + 1) / (a (n + 1) + evalCFTail a b k (n + 2)) * convDenAux a b n ≠ 0 := by
      have hnn : 0 ≤ b (n + 1) / (a (n + 1) + evalCFTail a b k (n + 2)) * convDenAux a b n :=
        mul_nonneg (div_nonneg (hb (n + 1) (by omega)) (by linarith)) hq0
      linarith
    have hD2 : a (n + 1) * convDenAux a b (n + 1) + b (n + 1) * convDenAux a b n +
        evalCFTail a b k (n + 2) * convDenAux a b (n + 1) ≠ 0 := by
      have hq2' : 0 < a (n + 1) * convDenAux a b (n + 1) + b (n + 1) * convDenAux a b n := hq2
      nlinarith
    rw [div_eq_div_iff hD1 hD2]
    field_simp [hden]
    ring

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
  refine ⟨convDenAux_pos ha hb n, ?_, ?_⟩
  · have h := evalCF_eq_conv_ratio_aux ha hb n 0
    simpa [evalCF, convNumAux, convDenAux] using h
  · induction n with
    | zero => simp [convNumAux, convDenAux]
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ (-1 : ℝ) (m + 1)]
      simp only [convNumAux, convDenAux]
      calc (a (m + 1) * convNumAux a b (m + 1) + b (m + 1) * convNumAux a b m) *
              convDenAux a b (m + 1) -
            convNumAux a b (m + 1) *
              (a (m + 1) * convDenAux a b (m + 1) + b (m + 1) * convDenAux a b m)
          = -b (m + 1) * (convNumAux a b (m + 1) * convDenAux a b m -
              convNumAux a b m * convDenAux a b (m + 1)) := by ring
        _ = -b (m + 1) * ((-1 : ℝ) ^ (m + 1) * ∏ k ∈ Finset.range m, b (k + 1)) := by rw [ih]
        _ = (-1 : ℝ) ^ (m + 1) * -1 *
              ((∏ k ∈ Finset.range m, b (k + 1)) * b (m + 1)) := by ring

private theorem wronskian_sol (s : ℝ) {Y Z : ℕ → ℝ}
    (hY : IsShiftRecurrenceSol s Y) (hZ : IsShiftRecurrenceSol s Z) (n : ℕ) :
    Y (n + 1) * Z n - Y n * Z (n + 1) =
      (Y 1 * Z 0 - Y 0 * Z 1) *
        ((-1 : ℝ) ^ n * ∏ k ∈ Finset.range n, shiftCoeffB s (k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hY m, hZ m, Finset.prod_range_succ, pow_succ]
    calc (shiftCoeffA s (m + 1) * Y (m + 1) + shiftCoeffB s (m + 1) * Y m) * Z (m + 1) -
          Y (m + 1) * (shiftCoeffA s (m + 1) * Z (m + 1) + shiftCoeffB s (m + 1) * Z m)
        = -shiftCoeffB s (m + 1) * (Y (m + 1) * Z m - Y m * Z (m + 1)) := by ring
      _ = -shiftCoeffB s (m + 1) * ((Y 1 * Z 0 - Y 0 * Z 1) *
            ((-1 : ℝ) ^ m * ∏ k ∈ Finset.range m, shiftCoeffB s (k + 1))) := by rw [ih]
      _ = (Y 1 * Z 0 - Y 0 * Z 1) * ((-1 : ℝ) ^ m * -1 *
            ((∏ k ∈ Finset.range m, shiftCoeffB s (k + 1)) * shiftCoeffB s (m + 1))) := by ring

private theorem convNumAux_isSol (s : ℝ) :
    IsShiftRecurrenceSol s (convNumAux (shiftCoeffA s) (shiftCoeffB s)) :=
  fun _ => rfl

private theorem convDenAux_isSol (s : ℝ) :
    IsShiftRecurrenceSol s (convDenAux (shiftCoeffA s) (shiftCoeffB s)) :=
  fun _ => rfl

private theorem shift_eq_zero_coeffs :
    shiftCoeffA 0 = coeffA ∧ shiftCoeffB 0 = coeffB := by
  constructor <;> ext n <;> simp [shiftCoeffA, shiftCoeffB, coeffA, coeffB]

private theorem cohen_eq_scaled_half (n : ℕ) :
    cohenCoeffA n = 4 * shiftCoeffA (1 / 2) n ∧
      (1 ≤ n → cohenCoeffB n = 16 * shiftCoeffB (1 / 2) n) := by
  refine ⟨?_, fun _ => ?_⟩
  · simp only [cohenCoeffA, shiftCoeffA]; ring
  · simp only [cohenCoeffB, shiftCoeffB]; ring

private theorem cohen_conv_scaling :
    ∀ n : ℕ,
      convNumAux cohenCoeffA cohenCoeffB (n + 1) =
        (4 : ℝ) ^ (n + 1) * convNumAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1) ∧
      convDenAux cohenCoeffA cohenCoeffB (n + 1) =
        (4 : ℝ) ^ n * convDenAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1)
  | 0 => ⟨by simpa [convNumAux] using (cohen_eq_scaled_half 0).1, by simp [convDenAux]⟩
  | 1 => by
    obtain ⟨ha0, _⟩ := cohen_eq_scaled_half 0
    obtain ⟨ha1, hb1⟩ := cohen_eq_scaled_half 1
    specialize hb1 le_rfl
    simp only [convNumAux, convDenAux, ha0, ha1, hb1]
    constructor <;> ring
  | n + 2 => by
    obtain ⟨hp1, hq1⟩ := cohen_conv_scaling (n + 1)
    obtain ⟨hp0, hq0⟩ := cohen_conv_scaling n
    obtain ⟨ha, hb⟩ := cohen_eq_scaled_half (n + 2)
    specialize hb (by omega)
    constructor
    · change cohenCoeffA (n + 2) * convNumAux cohenCoeffA cohenCoeffB (n + 1 + 1) +
          cohenCoeffB (n + 2) * convNumAux cohenCoeffA cohenCoeffB (n + 1) =
        (4 : ℝ) ^ (n + 2 + 1) *
          (shiftCoeffA (1 / 2) (n + 2) *
              convNumAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1 + 1) +
            shiftCoeffB (1 / 2) (n + 2) *
              convNumAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1))
      rw [ha, hb, hp1, hp0]; simp only [pow_succ]; ring
    · change cohenCoeffA (n + 2) * convDenAux cohenCoeffA cohenCoeffB (n + 1 + 1) +
          cohenCoeffB (n + 2) * convDenAux cohenCoeffA cohenCoeffB (n + 1) =
        (4 : ℝ) ^ (n + 2) *
          (shiftCoeffA (1 / 2) (n + 2) *
              convDenAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1 + 1) +
            shiftCoeffB (1 / 2) (n + 2) *
              convDenAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1))
      rw [ha, hb, hq1, hq0]; simp only [pow_succ]; ring

private theorem shiftCoeffA_pos {s : ℝ} (hs : -1 / 2 < s) {i : ℕ} (hi : 1 ≤ i) :
    0 < shiftCoeffA s i := by
  have hi' : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hx : (1 / 2 : ℝ) < (i : ℝ) + s := by linarith
  simp only [shiftCoeffA]
  nlinarith

private theorem shiftCoeffB_pos {s : ℝ} (hs : -1 / 2 < s) {i : ℕ} (hi : 1 ≤ i) :
    0 < shiftCoeffB s i := by
  have hi' : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hx : (1 / 2 : ℝ) < (i : ℝ) + s := by linarith
  simp only [shiftCoeffB]
  have h1 : 0 < (i : ℝ) + s := by linarith
  have h2 : 0 < 2 * ((i : ℝ) + s) - 1 := by linarith
  positivity

private theorem rec_sol_unique (s : ℝ) {Y Z : ℕ → ℝ}
    (hY : IsShiftRecurrenceSol s Y) (hZ : IsShiftRecurrenceSol s Z)
    (h0 : Y 0 = Z 0) (h1 : Y 1 = Z 1) : ∀ n, Y n = Z n
  | 0 => h0
  | 1 => h1
  | n + 2 => by rw [hY n, hZ n, rec_sol_unique s hY hZ h0 h1 (n + 1),
      rec_sol_unique s hY hZ h0 h1 n]

private theorem shift_prod_b_eq (s : ℝ) (n : ℕ) :
    ∏ k ∈ Finset.range n, shiftCoeffB s (k + 1) =
      (2 : ℝ) ^ (-(n : ℤ)) *
        (∏ k ∈ Finset.range n,
          (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) := by
      rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) + (-1 : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [hpow]
    simp only [shiftCoeffB, Nat.cast_add, Nat.cast_one]
    ring

/-! ## Section 2: Smooth-interior FTC helper and creative telescoping -/

private theorem ae_ne_two (a b : ℝ) :
    ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ a ∧ u ≠ b :=
  (MeasureTheory.ae_iff.mpr (by simp)).and (MeasureTheory.ae_iff.mpr (by simp))

private theorem contOn_lin_rpow {c d : ℝ} (p : ℝ) {S : Set ℝ}
    (hpos : ∀ u ∈ S, 0 < c + d * u) :
    ContinuousOn (fun u : ℝ => (c + d * u) ^ p) S :=
  ContinuousOn.rpow_const
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun u hu => Or.inl (ne_of_gt (hpos u hu)))

private theorem contOn_one_add_rpow (p : ℝ) {b : ℝ} :
    ContinuousOn (fun u : ℝ => (1 + u) ^ p) (Set.Icc 0 b) := by
  simpa using contOn_lin_rpow (c := 1) (d := 1) p (S := Set.Icc 0 b)
    (fun u hu => by linarith [hu.1])

private theorem intervalIntegrable_endpoint_kernel {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable (fun u : ℝ => u ^ a * (1 - u) ^ b * g u) MeasureTheory.volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ a * ((1 - u) ^ b * g u))
      MeasureTheory.volume 0 (1 / 2) := by
    have hra : IntervalIntegrable (fun u : ℝ => u ^ a) MeasureTheory.volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' ha
    have hcb : ContinuousOn (fun u : ℝ => (1 - u) ^ b * g u) (Set.uIcc 0 (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine ContinuousOn.mul ?_ (hg.mono (fun u hu => ⟨hu.1, by linarith [hu.2]⟩))
      exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun u hu => Or.inl (by linarith [hu.2]))
    exact (hra.continuousOn_mul hcb).congr (fun u _ => by ring)
  have h2 : IntervalIntegrable (fun u : ℝ => (1 - u) ^ b * (u ^ a * g u))
      MeasureTheory.volume (1 / 2) 1 := by
    have hrb : IntervalIntegrable (fun u : ℝ => (1 - u) ^ b) MeasureTheory.volume (1 / 2) 1 := by
      have h0 : IntervalIntegrable (fun v : ℝ => v ^ b) MeasureTheory.volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' hb
      have hcomp := h0.comp_sub_left 1
      norm_num at hcomp
      exact hcomp.symm
    have hca : ContinuousOn (fun u : ℝ => u ^ a * g u) (Set.uIcc (1 / 2) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      refine ContinuousOn.mul ?_ (hg.mono (fun u hu => ⟨by linarith [hu.1], hu.2⟩))
      exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (by linarith [hu.1]))
    exact (hrb.continuousOn_mul hca).congr (fun u _ => by ring)
  have h2' : IntervalIntegrable (fun u : ℝ => u ^ a * ((1 - u) ^ b * g u))
      MeasureTheory.volume (1 / 2) 1 :=
    h2.congr (fun u _ => by ring)
  exact (h1.trans h2').congr (fun u _ => by ring)

private theorem integral_zero_one_eq_of_hasDerivAt {f F : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (hF0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hF1 : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f u) u) :
    ∫ u in (0 : ℝ)..1, f u = 0 := by
  have hsub : Filter.Tendsto (fun e : ℝ => (1 : ℝ) - e)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds.sub Filter.tendsto_id :
        Filter.Tendsto (fun e : ℝ => (1 : ℝ) - e) (nhds 0) (nhds (1 - 0))).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
      simp only [Set.mem_Iio]; linarith
  have hint_lim : Filter.Tendsto (fun e : ℝ => ∫ u in e..(1 - e), f u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0 : ℝ)..1, f u)) := by
    have hl : Filter.Tendsto (fun e : ℝ => ∫ u in (0 : ℝ)..e, f u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, f u) (Set.Icc 0 1) :=
        by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
          intervalIntegral.continuousOn_primitive_interval' hf Set.left_mem_uIcc
      have h0 : ContinuousWithinAt (fun x => ∫ u in (0 : ℝ)..x, f u) (Set.Ioi 0) 0 := by
        refine (hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin ?_
        exact Icc_mem_nhdsGT zero_lt_one
      simpa using h0.tendsto
    have hr : Filter.Tendsto (fun e : ℝ => ∫ u in (0 : ℝ)..(1 - e), f u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0 : ℝ)..1, f u)) := by
      have hc : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, f u) (Set.Icc 0 1) :=
        by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
          intervalIntegral.continuousOn_primitive_interval' hf Set.left_mem_uIcc
      have h1 : ContinuousWithinAt (fun x => ∫ u in (0 : ℝ)..x, f u) (Set.Iio 1) 1 := by
        refine (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin ?_
        exact Icc_mem_nhdsLT zero_lt_one
      exact h1.tendsto.comp hsub
    have hsplit : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ u in (0 : ℝ)..(1 - e), f u) - (∫ u in (0 : ℝ)..e, f u) =
          ∫ u in e..(1 - e), f u := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with e he
      have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
      have hf1 : IntervalIntegrable f MeasureTheory.volume 0 e :=
        hf.mono_set (by
          rw [h01, Set.uIcc_of_le (show (0 : ℝ) ≤ e from le_of_lt he.1)]
          exact fun u hu => ⟨hu.1, by linarith [hu.2, he.2]⟩)
      have hf2 : IntervalIntegrable f MeasureTheory.volume e (1 - e) :=
        hf.mono_set (by
          rw [h01, Set.uIcc_of_le (show e ≤ 1 - e by linarith [he.2])]
          exact fun u hu => ⟨by linarith [hu.1, he.1], by linarith [hu.2, he.1]⟩)
      linarith [intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
    simpa using (hr.sub hl).congr' hsplit
  have hftc : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ u in e..(1 - e), f u) = F (1 - e) - F e := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with e he
    have hle : e ≤ 1 - e := by linarith [he.2]
    have hsubI : ∀ u ∈ Set.uIcc e (1 - e), u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hle]
      exact fun u hu => ⟨by linarith [hu.1, he.1], by linarith [hu.2, he.1]⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hderiv u (hsubI u hu)) ?_
    exact hf.mono_set (by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
      exact fun u hu => ⟨by linarith [hu.1, he.1], by linarith [hu.2, he.1]⟩)
  have hzero : Filter.Tendsto (fun e : ℝ => F (1 - e) - F e)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (hF1.comp hsub).sub hF0
  exact tendsto_nhds_unique hint_lim (hzero.congr' (hftc.mono fun _ h => h.symm))

private theorem tendsto_endpoint_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Filter.Tendsto (fun u : ℝ => u ^ a * (1 - u) ^ b * g u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun u : ℝ => u ^ a * (1 - u) ^ b * g u)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hc : ContinuousOn (fun u : ℝ => u ^ a * (1 - u) ^ b * g u) (Set.Icc 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) hg
    · exact continuousOn_id.rpow_const (fun _ _ => Or.inr (le_of_lt ha))
    · exact (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr (le_of_lt hb))
  constructor
  · have h0 : ContinuousWithinAt (fun u : ℝ => u ^ a * (1 - u) ^ b * g u) (Set.Ioi 0) 0 :=
      (hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
    simpa [Real.zero_rpow (ne_of_gt ha)] using h0.tendsto
  · have h1 : ContinuousWithinAt (fun u : ℝ => u ^ a * (1 - u) ^ b * g u) (Set.Iio 1) 1 :=
      (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)
    simpa [Real.zero_rpow (ne_of_gt hb)] using h1.tendsto

private theorem hasDerivAt_kernel_poly (a b c : ℝ) {P P' : ℝ → ℝ} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hP : HasDerivAt P (P' u) u) :
    HasDerivAt (fun t : ℝ => t ^ a * (1 - t) ^ b * ((1 + t) ^ c * P t))
      (u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 + u) ^ (c - 1) *
        ((a * (1 - u) * (1 + u) - b * u * (1 + u) + c * u * (1 - u)) * P u +
          u * (1 - u) * (1 + u) * P' u)) u := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have da : HasDerivAt (fun t : ℝ => t ^ a) (a * u ^ (a - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0))
  have db : HasDerivAt (fun t : ℝ => (1 - t) ^ b) (-b * (1 - u) ^ (b - 1)) u := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := (hasDerivAt_id' u).const_sub 1
    simpa [neg_mul] using h1.rpow_const (p := b) (Or.inl (ne_of_gt h1mu))
  have dc : HasDerivAt (fun t : ℝ => (1 + t) ^ c) (c * (1 + u) ^ (c - 1)) u := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
    simpa using h1.rpow_const (p := c) (Or.inl (ne_of_gt h1pu))
  have dprod : HasDerivAt (fun t : ℝ => t ^ a * (1 - t) ^ b * ((1 + t) ^ c * P t))
      ((a * u ^ (a - 1) * (1 - u) ^ b + u ^ a * (-b * (1 - u) ^ (b - 1))) *
          ((1 + u) ^ c * P u) +
        u ^ a * (1 - u) ^ b * (c * (1 + u) ^ (c - 1) * P u + (1 + u) ^ c * P' u)) u :=
    (da.mul db).mul (dc.mul hP)
  have rpa : u ^ a = u ^ (a - 1) * u := by
    rw [← Real.rpow_add_one (ne_of_gt hu0)]; congr 1; ring
  have rpb : (1 - u) ^ b = (1 - u) ^ (b - 1) * (1 - u) := by
    rw [← Real.rpow_add_one (ne_of_gt h1mu)]; congr 1; ring
  have rpc : (1 + u) ^ c = (1 + u) ^ (c - 1) * (1 + u) := by
    rw [← Real.rpow_add_one (ne_of_gt h1pu)]; congr 1; ring
  have heq : (a * u ^ (a - 1) * (1 - u) ^ b + u ^ a * (-b * (1 - u) ^ (b - 1))) *
        ((1 + u) ^ c * P u) +
      u ^ a * (1 - u) ^ b * (c * (1 + u) ^ (c - 1) * P u + (1 + u) ^ c * P' u) =
      u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 + u) ^ (c - 1) *
        ((a * (1 - u) * (1 + u) - b * u * (1 + u) + c * u * (1 - u)) * P u +
          u * (1 - u) * (1 + u) * P' u) := by
    rw [rpa, rpb, rpc]; ring
  exact heq ▸ dprod

private theorem zeilberger_poly_identity (x u : ℝ) :
    (((x - 1 / 2) * (1 - u) * (1 + u) - x * u * (1 + u) + (-(2 * x)) * u * (1 - u)) *
        zeilbergerCert x u +
      u * (1 - u) * (1 + u) *
        ((168 - 208 * x + 10 * x ^ 2 + 20 * x ^ 3) +
          2 * (-84 + 296 * x - 292 * x ^ 2 + 72 * x ^ 3) * u +
          3 * (-84 - 112 * x + 374 * x ^ 2 - 180 * x ^ 3) * u ^ 2)) =
    (2 - 5 * u) *
      (2 * (2 * x) * (2 * x - 1) * (2 * x - 2) * (2 * x - 3) * u ^ 2 * (1 - u) ^ 2 +
        (7 * x ^ 2 + 17 * x + 7) * (2 * x - 2) * (2 * x - 3) * u * (1 - u) * (1 + u) ^ 2 -
        x ^ 2 * (2 * x - 1) ^ 2 * (1 + u) ^ 4) := by
  simp only [zeilbergerCert]
  ring

private theorem padeIntegral_integrable {x : ℝ} (hx : -3 / 2 < x) :
    IntervalIntegrable
      (fun u : ℝ => u ^ (x + 1 / 2) * (1 - u) ^ (x + 1) * (2 - 5 * u) / (1 + u) ^ (2 * x + 1))
      MeasureTheory.volume 0 1 := by
  have hg : ContinuousOn (fun u : ℝ => (2 - 5 * u) / (1 + u) ^ (2 * x + 1)) (Set.Icc 0 1) := by
    refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · exact (contOn_one_add_rpow _)
    · exact fun u hu => ne_of_gt (Real.rpow_pos_of_pos (by linarith [hu.1]) _)
  exact (intervalIntegrable_endpoint_kernel (a := x + 1 / 2) (b := x + 1)
    (by linarith) (by linarith) hg).congr
    (fun u _ => by ring)

/-- Creative-telescoping three-term relation for `padeIntegral`, proved for every real `x > 1 / 2`
by integrating the exact derivative determined by `zeilbergerCert` over `[0, 1]`. -/
theorem pade_zeilberger_recurrence {x : ℝ} (hx : 1 / 2 < x) :
    2 * (2 * x) * (2 * x - 1) * (2 * x - 2) * (2 * x - 3) * padeIntegral x +
      (7 * x ^ 2 + 17 * x + 7) * (2 * x - 2) * (2 * x - 3) * padeIntegral (x - 1) -
      x ^ 2 * (2 * x - 1) ^ 2 * padeIntegral (x - 2) = 0 := by
  let c0 : ℝ := 2 * (2 * x) * (2 * x - 1) * (2 * x - 2) * (2 * x - 3)
  let c1 : ℝ := (7 * x ^ 2 + 17 * x + 7) * (2 * x - 2) * (2 * x - 3)
  let c2 : ℝ := x ^ 2 * (2 * x - 1) ^ 2
  let f0 : ℝ → ℝ := fun u =>
    u ^ (x + 1 / 2) * (1 - u) ^ (x + 1) * (2 - 5 * u) / (1 + u) ^ (2 * x + 1)
  let f1 : ℝ → ℝ := fun u =>
    u ^ (x - 1 + 1 / 2) * (1 - u) ^ (x - 1 + 1) * (2 - 5 * u) / (1 + u) ^ (2 * (x - 1) + 1)
  let f2 : ℝ → ℝ := fun u =>
    u ^ (x - 2 + 1 / 2) * (1 - u) ^ (x - 2 + 1) * (2 - 5 * u) / (1 + u) ^ (2 * (x - 2) + 1)
  have hi0 : IntervalIntegrable f0 MeasureTheory.volume 0 1 := padeIntegral_integrable (by linarith)
  have hi1 : IntervalIntegrable f1 MeasureTheory.volume 0 1 := padeIntegral_integrable (by linarith)
  have hi2 : IntervalIntegrable f2 MeasureTheory.volume 0 1 := padeIntegral_integrable (by linarith)
  have hcomb : c0 * padeIntegral x + c1 * padeIntegral (x - 1) - c2 * padeIntegral (x - 2) =
      ∫ u in (0 : ℝ)..1, (c0 * f0 u + c1 * f1 u - c2 * f2 u) := by
    simp only [padeIntegral, f0, f1, f2]
    rw [intervalIntegral.integral_sub ((hi0.const_mul c0).add (hi1.const_mul c1))
      (hi2.const_mul c2),
      intervalIntegral.integral_add (hi0.const_mul c0) (hi1.const_mul c1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hcomb]
  let F : ℝ → ℝ := fun u =>
    u ^ (x - 1 / 2) * (1 - u) ^ x * ((1 + u) ^ (-(2 * x)) * zeilbergerCert x u)
  have hgF : ContinuousOn (fun u : ℝ => (1 + u) ^ (-(2 * x)) * zeilbergerCert x u)
      (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (contOn_one_add_rpow _)
    · unfold zeilbergerCert; fun_prop
  obtain ⟨hF0, hF1⟩ := tendsto_endpoint_zero (a := x - 1 / 2) (b := x)
    (by linarith) (by linarith) hgF
  refine integral_zero_one_eq_of_hasDerivAt
    (((hi0.const_mul c0).add (hi1.const_mul c1)).sub (hi2.const_mul c2))
    hF0 hF1 ?_
  intro u hu
  have hcert : HasDerivAt (fun t : ℝ => zeilbergerCert x t)
      ((168 - 208 * x + 10 * x ^ 2 + 20 * x ^ 3) +
        2 * (-84 + 296 * x - 292 * x ^ 2 + 72 * x ^ 3) * u +
        3 * (-84 - 112 * x + 374 * x ^ 2 - 180 * x ^ 3) * u ^ 2) u := by
    simp only [zeilbergerCert]
    have hd : HasDerivAt (fun t : ℝ =>
        (4 * x ^ 2 - 8 * x ^ 3) +
          (168 - 208 * x + 10 * x ^ 2 + 20 * x ^ 3) * t +
          (-84 + 296 * x - 292 * x ^ 2 + 72 * x ^ 3) * t ^ 2 +
          (-84 - 112 * x + 374 * x ^ 2 - 180 * x ^ 3) * t ^ 3)
      (0 + (168 - 208 * x + 10 * x ^ 2 + 20 * x ^ 3) * 1 +
        (-84 + 296 * x - 292 * x ^ 2 + 72 * x ^ 3) * (2 * u ^ (2 - 1) * 1) +
        (-84 - 112 * x + 374 * x ^ 2 - 180 * x ^ 3) * (3 * u ^ (3 - 1) * 1)) u :=
      (((hasDerivAt_const u _).add ((hasDerivAt_id' u).const_mul _)).add
        (((hasDerivAt_id' u).pow 2).const_mul _)).add
        (((hasDerivAt_id' u).pow 3).const_mul _)
    convert hd using 1; ring
  have hd := hasDerivAt_kernel_poly (x - 1 / 2) x (-(2 * x))
    (P := fun t => zeilbergerCert x t)
    (P' := fun t => (168 - 208 * x + 10 * x ^ 2 + 20 * x ^ 3) +
      2 * (-84 + 296 * x - 292 * x ^ 2 + 72 * x ^ 3) * t +
      3 * (-84 - 112 * x + 374 * x ^ 2 - 180 * x ^ 3) * t ^ 2) hu.1 hu.2 hcert
  rw [zeilberger_poly_identity] at hd
  refine hd.congr_deriv ?_
  symm
  have hu0 : 0 < u := hu.1
  have h1mu : 0 < 1 - u := by linarith [hu.2]
  have h1pu : 0 < 1 + u := by linarith [hu.1]
  have hu2 : u ^ (x + 1 / 2) = u ^ (x - 1 / 2 - 1) * u ^ 2 := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu0]; congr 1; push_cast; ring
  have hu1 : u ^ (x - 1 + 1 / 2) = u ^ (x - 1 / 2 - 1) * u := by
    rw [← Real.rpow_add_one (ne_of_gt hu0)]; congr 1; ring
  have hu0' : u ^ (x - 2 + 1 / 2) = u ^ (x - 1 / 2 - 1) := by congr 1; ring
  have hm2 : (1 - u) ^ (x + 1) = (1 - u) ^ (x - 1) * (1 - u) ^ 2 := by
    rw [← Real.rpow_natCast (1 - u) 2, ← Real.rpow_add h1mu]; congr 1; push_cast; ring
  have hm1 : (1 - u) ^ (x - 1 + 1) = (1 - u) ^ (x - 1) * (1 - u) := by
    rw [← Real.rpow_add_one (ne_of_gt h1mu)]
  have hm0 : (1 - u) ^ (x - 2 + 1) = (1 - u) ^ (x - 1) := by congr 1; ring
  have hp0 : ((1 + u) ^ (2 * x + 1))⁻¹ = (1 + u) ^ (-(2 * x) - 1) := by
    rw [← Real.rpow_neg (le_of_lt h1pu)]; congr 1; ring
  have hp1 : ((1 + u) ^ (2 * (x - 1) + 1))⁻¹ = (1 + u) ^ (-(2 * x) - 1) * (1 + u) ^ 2 := by
    rw [← Real.rpow_neg (le_of_lt h1pu), ← Real.rpow_natCast (1 + u) 2, ← Real.rpow_add h1pu]
    congr 1; push_cast; ring
  have hp2 : ((1 + u) ^ (2 * (x - 2) + 1))⁻¹ = (1 + u) ^ (-(2 * x) - 1) * (1 + u) ^ 4 := by
    rw [← Real.rpow_neg (le_of_lt h1pu), ← Real.rpow_natCast (1 + u) 4, ← Real.rpow_add h1pu]
    congr 1; push_cast; ring
  dsimp only [f0, f1, f2, c0, c1, c2]
  rw [div_eq_mul_inv (_ * (2 - 5 * u)), div_eq_mul_inv (_ * (2 - 5 * u)),
    div_eq_mul_inv (_ * (2 - 5 * u)), hu2, hu1, hu0', hm2, hm1, hm0, hp0, hp1, hp2]
  ring

/-! ## Section 3: Double integration by parts, Mobius folding, and `masterKernel` -/

private theorem saddlePhi_properties {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < saddlePhi u ∧
      1 / 8 - saddlePhi u = (1 - 3 * u) ^ 2 / (8 * (1 + u) ^ 2) ∧
      saddlePhi (mobiusFold u) = saddlePhi u := by
  have h1pu : (1 + u) ≠ 0 := ne_of_gt (by linarith)
  have h13u : (1 + 3 * u) ≠ 0 := ne_of_gt (by linarith)
  have h1mu : 0 < 1 - u := by linarith
  refine ⟨by simp only [saddlePhi]; positivity, ?_, ?_⟩
  · simp only [saddlePhi]; field_simp [h1pu]; ring
  · simp only [saddlePhi, mobiusFold]
    have hden : 1 + (1 - u) / (1 + 3 * u) ≠ 0 := by
      have : 1 + (1 - u) / (1 + 3 * u) = 2 * (1 + u) / (1 + 3 * u) := by
        field_simp [h13u]; ring
      rw [this]; positivity
    field_simp [h1pu, h13u, hden]; ring

private theorem pade_double_ibp {x : ℝ} (hx : -3 / 2 < x) :
    padeIntegral x = (2 * x + 1) * (2 * x + 2) *
      ∫ u in (0 : ℝ)..1,
        u ^ (x + 1 / 2) * (1 - u) ^ (x + 1) * (1 - 3 * u) / (1 + u) ^ (2 * x + 3) := by
  let g1 : ℝ → ℝ := fun u =>
    u ^ (x + 1 / 2) * (1 - u) ^ (x + 1) * (3 * u - 1) / (1 + u) ^ (2 * x + 2)
  let g2 : ℝ → ℝ := fun u =>
    u ^ (x + 1 / 2) * (1 - u) ^ (x + 1) * (1 - 3 * u) / (1 + u) ^ (2 * x + 3)
  have hi0 := padeIntegral_integrable hx
  have hi1 : IntervalIntegrable g1 MeasureTheory.volume 0 1 := by
    have hc : ContinuousOn (fun u : ℝ => (3 * u - 1) / (1 + u) ^ (2 * x + 2)) (Set.Icc 0 1) :=
      ContinuousOn.div (by fun_prop)
        (contOn_one_add_rpow _)
        (fun u hu => ne_of_gt (Real.rpow_pos_of_pos (by linarith [hu.1]) _))
    exact (intervalIntegrable_endpoint_kernel (a := x + 1 / 2) (b := x + 1)
      (by linarith) (by linarith) hc).congr
      (fun u _ => by simp only [g1]; ring)
  have hi2 : IntervalIntegrable g2 MeasureTheory.volume 0 1 := by
    have hc : ContinuousOn (fun u : ℝ => (1 - 3 * u) / (1 + u) ^ (2 * x + 3)) (Set.Icc 0 1) :=
      ContinuousOn.div (by fun_prop)
        (contOn_one_add_rpow _)
        (fun u hu => ne_of_gt (Real.rpow_pos_of_pos (by linarith [hu.1]) _))
    exact (intervalIntegrable_endpoint_kernel (a := x + 1 / 2) (b := x + 1)
      (by linarith) (by linarith) hc).congr
      (fun u _ => by simp only [g2]; ring)
  -- Step 1: padeIntegral x = (2 * x + 1) * ∫ g1 via F1(u) = 2 u^{x+3/2} (1-u)^{x+2} (1+u)^{-2x-1}
  have hstep1 : padeIntegral x - (2 * x + 1) * (∫ u in (0 : ℝ)..1, g1 u) = 0 := by
    simp only [padeIntegral]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi0 (hi1.const_mul (2 * x + 1))]
    let F1 : ℝ → ℝ := fun u =>
      u ^ (x + 3 / 2) * (1 - u) ^ (x + 2) * ((1 + u) ^ (-(2 * x + 1)) * 2)
    have hc1 : ContinuousOn (fun u : ℝ => (1 + u) ^ (-(2 * x + 1)) * (2 : ℝ)) (Set.Icc 0 1) :=
      ContinuousOn.mul ((contOn_one_add_rpow _)) continuousOn_const
    obtain ⟨h0, h1⟩ := tendsto_endpoint_zero (a := x + 3 / 2) (b := x + 2)
      (by linarith) (by linarith) hc1
    refine integral_zero_one_eq_of_hasDerivAt (hi0.sub (hi1.const_mul (2 * x + 1)))
      h0 h1 ?_
    intro u hu
    have hd := hasDerivAt_kernel_poly (x + 3 / 2) (x + 2) (-(2 * x + 1))
      (P := fun _ => (2 : ℝ)) (P' := fun _ => (0 : ℝ)) hu.1 hu.2
      (hasDerivAt_const u (2 : ℝ))
    refine hd.congr_deriv ?_
    symm
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have hp1 : ((1 + u) ^ (2 * x + 2))⁻¹ = (1 + u) ^ (-(2 * x + 1) - 1) := by
      rw [← Real.rpow_neg (le_of_lt h1pu)]; congr 1; ring
    have hp0 : ((1 + u) ^ (2 * x + 1))⁻¹ = (1 + u) ^ (-(2 * x + 1) - 1) * (1 + u) := by
      rw [← Real.rpow_neg (le_of_lt h1pu), ← Real.rpow_add_one (ne_of_gt h1pu)]; congr 1; ring
    dsimp only [g1]
    rw [show x + 3 / 2 - 1 = x + 1 / 2 by ring, show x + 2 - 1 = x + 1 by ring,
      div_eq_mul_inv (_ * (2 - 5 * u)), div_eq_mul_inv (_ * (3 * u - 1)), hp0, hp1]
    ring
  -- Step 2: ∫ g1 = (2 * x + 2) * ∫ g2 via F2(u) = -2 u^{x+3/2} (1-u)^{x+2} (1+u)^{-2x-2}
  have hstep2 : (∫ u in (0 : ℝ)..1, g1 u) - (2 * x + 2) * (∫ u in (0 : ℝ)..1, g2 u) = 0 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul (2 * x + 2))]
    let F2 : ℝ → ℝ := fun u =>
      u ^ (x + 3 / 2) * (1 - u) ^ (x + 2) * ((1 + u) ^ (-(2 * x + 2)) * (-2))
    have hc2 : ContinuousOn (fun u : ℝ => (1 + u) ^ (-(2 * x + 2)) * (-2 : ℝ)) (Set.Icc 0 1) :=
      ContinuousOn.mul ((contOn_one_add_rpow _)) continuousOn_const
    obtain ⟨h0, h1⟩ := tendsto_endpoint_zero (a := x + 3 / 2) (b := x + 2)
      (by linarith) (by linarith) hc2
    refine integral_zero_one_eq_of_hasDerivAt (hi1.sub (hi2.const_mul (2 * x + 2)))
      h0 h1 ?_
    intro u hu
    have hd := hasDerivAt_kernel_poly (x + 3 / 2) (x + 2) (-(2 * x + 2))
      (P := fun _ => (-2 : ℝ)) (P' := fun _ => (0 : ℝ)) hu.1 hu.2
      (hasDerivAt_const u (-2 : ℝ))
    refine hd.congr_deriv ?_
    symm
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have hp2 : ((1 + u) ^ (2 * x + 3))⁻¹ = (1 + u) ^ (-(2 * x + 2) - 1) := by
      rw [← Real.rpow_neg (le_of_lt h1pu)]; congr 1; ring
    have hp1 : ((1 + u) ^ (2 * x + 2))⁻¹ = (1 + u) ^ (-(2 * x + 2) - 1) * (1 + u) := by
      rw [← Real.rpow_neg (le_of_lt h1pu), ← Real.rpow_add_one (ne_of_gt h1pu)]; congr 1; ring
    dsimp only [g1, g2]
    rw [show x + 3 / 2 - 1 = x + 1 / 2 by ring, show x + 2 - 1 = x + 1 by ring,
      div_eq_mul_inv (_ * (3 * u - 1)), div_eq_mul_inv (_ * (1 - 3 * u)), hp1, hp2]
    ring
  have h1' : padeIntegral x = (2 * x + 1) * ∫ u in (0 : ℝ)..1, g1 u := sub_eq_zero.mp hstep1
  have h2' : (∫ u in (0 : ℝ)..1, g1 u) = (2 * x + 2) * ∫ u in (0 : ℝ)..1, g2 u :=
    sub_eq_zero.mp hstep2
  rw [h1', h2', ← mul_assoc]

private theorem foldWeight_pos {u : ℝ} (hu0 : 0 < u) (hu3 : u < 1 / 3) :
    0 < foldWeight u := by
  simp only [foldWeight]
  have h1 : 0 < 1 - 3 * u := by linarith
  have h2 : 0 < 1 + u := by linarith
  have h3 : 0 < 1 + 3 * u := by linarith
  have h4 : 0 < 1 - u := by linarith
  positivity

private theorem foldWeight_continuousOn :
    ContinuousOn foldWeight (Set.Icc 0 (1 / 3)) := by
  unfold foldWeight
  refine ContinuousOn.div (by fun_prop) ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) ?_
    · exact (contOn_lin_rpow (c := 1) (d := 3) _ (fun u hu => by linarith [hu.1]))
    · refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) ?_
      · exact (continuousOn_const.sub continuousOn_id).sqrt
      · exact (contOn_lin_rpow (c := 1) (d := 3) _ (fun u hu => by linarith [hu.1]))
      · exact continuousOn_const.mul continuousOn_id.sqrt
  · intro u hu
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < (1 + 3 * u) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith [hu.1]) _
    have h3 : 0 < √(1 - u) := Real.sqrt_pos.mpr (by linarith [hu.2])
    have h4 : 0 ≤ 4 * √u := by positivity
    exact ne_of_gt (mul_pos (mul_pos h1 h2) (by nlinarith))

private theorem masterKernel_integrand_eq {x u : ℝ} (hu0 : 0 < u) (hu3 : u < 1 / 3) :
    saddlePhi u ^ (x + 1 / 2) * foldWeight u =
      u ^ (x + 1 / 2) * ((1 - u) ^ (x + 1 / 2) / (1 + u) ^ (2 * x + 1) * foldWeight u) := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  simp only [saddlePhi]
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (le_of_lt hu0) (le_of_lt h1mu),
    show ((1 + u) ^ 2) ^ (x + 1 / 2) = (1 + u) ^ (2 * x + 1) by
      rw [← Real.rpow_natCast (1 + u) 2, ← Real.rpow_mul (le_of_lt h1pu)]
      congr 1; push_cast; ring]
  ring

private theorem masterKernel_integrable {x : ℝ} (hx : -3 / 2 < x) :
    IntervalIntegrable (fun u : ℝ => saddlePhi u ^ (x + 1 / 2) * foldWeight u)
      MeasureTheory.volume 0 (1 / 3) := by
  have hra : IntervalIntegrable (fun u : ℝ => u ^ (x + 1 / 2)) MeasureTheory.volume 0 (1 / 3) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcg : ContinuousOn
      (fun u : ℝ => (1 - u) ^ (x + 1 / 2) / (1 + u) ^ (2 * x + 1) * foldWeight u)
      (Set.uIcc 0 (1 / 3)) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ ?_) foldWeight_continuousOn
    · exact (continuousOn_const.sub continuousOn_id).rpow_const
        (fun u hu => Or.inl (ne_of_gt (show (0 : ℝ) < 1 - u by linarith [hu.2])))
    · exact (contOn_one_add_rpow _)
    · exact fun u hu => ne_of_gt (Real.rpow_pos_of_pos (by linarith [hu.1]) _)
  refine (hra.continuousOn_mul hcg).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  have hno := ae_ne_two 0 (1 / 3)
  filter_upwards [hno] with u ⟨h0, h3⟩ hu
  rw [mul_comm]
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hu
  exact (masterKernel_integrand_eq (lt_of_le_of_ne (le_of_lt hu.1) h0.symm)
    (lt_of_le_of_ne hu.2 h3)).symm

private theorem mobius_fold_pointwise {x u : ℝ} (hu0 : 0 < u) (hu3 : u < 1 / 3) :
    let g2 : ℝ → ℝ := fun t =>
      t ^ (x + 1 / 2) * (1 - t) ^ (x + 1) * (1 - 3 * t) / (1 + t) ^ (2 * x + 3)
    g2 u + g2 (mobiusFold u) * (4 / (1 + 3 * u) ^ 2) =
      saddlePhi u ^ (x + 1 / 2) * foldWeight u := by
  intro g2
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have h13u : 0 < 1 + 3 * u := by linarith
  have hv0 : 0 < mobiusFold u := by simp only [mobiusFold]; positivity
  have hv1 : mobiusFold u < 1 := by
    simp only [mobiusFold]; rw [div_lt_one h13u]; linarith
  have hphi_eq : ∀ t : ℝ, 0 < t → t < 1 →
      g2 t = saddlePhi t ^ (x + 1 / 2) * (√(1 - t) * (1 - 3 * t) / (1 + t) ^ 2) := by
    intro t ht0 ht1
    have htm : 0 < 1 - t := by linarith
    have htp : 0 < 1 + t := by linarith
    simp only [g2, saddlePhi]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (le_of_lt ht0) (le_of_lt htm),
      ← Real.rpow_natCast (1 + t) 2, ← Real.rpow_mul (le_of_lt htp),
      Real.sqrt_eq_rpow]
    have hm : (1 - t) ^ (x + 1) = (1 - t) ^ (x + 1 / 2) * (1 - t) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add htm]; congr 1; ring
    have hpp : (1 + t) ^ ((2 : ℕ) * (x + 1 / 2)) = (1 + t) ^ (2 * x + 1) := by
      congr 1; push_cast; ring
    have hp : (1 + t) ^ (2 * x + 3) = (1 + t) ^ (2 * x + 1) * (1 + t) ^ 2 := by
      rw [← Real.rpow_natCast (1 + t) 2, ← Real.rpow_add htp]; congr 1; push_cast; ring
    rw [hpp, hm, hp]
    have htp1 : (1 + t) ^ (2 * x + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos htp _)
    field_simp [htp1, ne_of_gt htp]
    rw [Real.rpow_natCast]
  rw [hphi_eq u hu0 (by linarith), hphi_eq (mobiusFold u) hv0 hv1,
    (saddlePhi_properties hu0 (by linarith)).2.2]
  rw [show saddlePhi u ^ (x + 1 / 2) * (√(1 - u) * (1 - 3 * u) / (1 + u) ^ 2) +
      saddlePhi u ^ (x + 1 / 2) *
        (√(1 - mobiusFold u) * (1 - 3 * mobiusFold u) / (1 + mobiusFold u) ^ 2) *
        (4 / (1 + 3 * u) ^ 2) =
      saddlePhi u ^ (x + 1 / 2) *
        (√(1 - u) * (1 - 3 * u) / (1 + u) ^ 2 +
          √(1 - mobiusFold u) * (1 - 3 * mobiusFold u) / (1 + mobiusFold u) ^ 2 *
            (4 / (1 + 3 * u) ^ 2)) by ring]
  congr 1
  have h1mv : 1 - mobiusFold u = 4 * u / (1 + 3 * u) := by
    simp only [mobiusFold]; field_simp [ne_of_gt h13u]; ring
  have h13v : 1 - 3 * mobiusFold u = -2 * (1 - 3 * u) / (1 + 3 * u) := by
    simp only [mobiusFold]; field_simp [ne_of_gt h13u]; ring
  have h1pv : 1 + mobiusFold u = 2 * (1 + u) / (1 + 3 * u) := by
    simp only [mobiusFold]; field_simp [ne_of_gt h13u]; ring
  have hsqv : √(1 - mobiusFold u) = 2 * √u / √(1 + 3 * u) := by
    rw [h1mv, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr32 : (1 + 3 * u) ^ (3 / 2 : ℝ) = (1 + 3 * u) * √(1 + 3 * u) := by
    rw [Real.sqrt_eq_rpow, show (1 + 3 * u) * (1 + 3 * u) ^ (1 / 2 : ℝ) =
      (1 + 3 * u) ^ (1 : ℝ) * (1 + 3 * u) ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add h13u]
    norm_num
  have hsq13 : √(1 + 3 * u) ^ 2 = 1 + 3 * u := Real.sq_sqrt (le_of_lt h13u)
  have hdiff : (√(1 - u) * (1 + 3 * u) ^ (3 / 2 : ℝ) - 4 * √u) *
      (√(1 - u) * (1 + 3 * u) ^ (3 / 2 : ℝ) + 4 * √u) = (1 - 3 * u) ^ 3 * (1 + u) := by
    calc (√(1 - u) * (1 + 3 * u) ^ (3 / 2 : ℝ) - 4 * √u) *
            (√(1 - u) * (1 + 3 * u) ^ (3 / 2 : ℝ) + 4 * √u)
        = √(1 - u) ^ 2 * ((1 + 3 * u) ^ 2 * √(1 + 3 * u) ^ 2) - 16 * √u ^ 2 := by
          rw [hr32]; ring
      _ = (1 - u) * (1 + 3 * u) ^ 3 - 16 * u := by
          rw [Real.sq_sqrt (le_of_lt h1mu), hsq13, Real.sq_sqrt (le_of_lt hu0)]; ring
      _ = (1 - 3 * u) ^ 3 * (1 + u) := by ring
  have hsum_pos : 0 < √(1 - u) * (1 + 3 * u) ^ (3 / 2 : ℝ) + 4 * √u := by positivity
  simp only [foldWeight]
  rw [hsqv, h13v, h1pv]
  have hs13_ne : √(1 + 3 * u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h13u)
  have hr32_ne : (1 + 3 * u) ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h13u _)
  have hsimp : √(1 - u) * (1 - 3 * u) / (1 + u) ^ 2 +
      2 * √u / √(1 + 3 * u) * (-2 * (1 - 3 * u) / (1 + 3 * u)) /
        (2 * (1 + u) / (1 + 3 * u)) ^ 2 * (4 / (1 + 3 * u) ^ 2) =
      (1 - 3 * u) * (√(1 - u) * (1 + 3 * u) ^ (3 / 2 : ℝ) - 4 * √u) /
        ((1 + u) ^ 2 * (1 + 3 * u) ^ (3 / 2 : ℝ)) := by
    rw [hr32]
    field_simp [ne_of_gt h1pu, ne_of_gt h13u, hs13_ne]
    ring
  rw [hsimp]
  field_simp [ne_of_gt h1pu, hr32_ne, ne_of_gt hsum_pos]
  linear_combination (1 - 3 * u) * hdiff

private theorem hasDerivAt_mobiusFold {u : ℝ} (hu : 0 < 1 + 3 * u) :
    HasDerivAt mobiusFold (-4 / (1 + 3 * u) ^ 2) u := by
  unfold mobiusFold
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := (hasDerivAt_id' u).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 + 3 * t) 3 u := by
    simpa using ((hasDerivAt_id' u).const_mul 3).const_add (1 : ℝ)
  exact (h1.div h2 (ne_of_gt hu)).congr_deriv (by congr 1; ring)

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
  -- Part 1: padeIntegral x = (2 * x + 1) * (2 * x + 2) * masterKernel x
  have hfact : ∀ x : ℝ, -3 / 2 < x →
      padeIntegral x = (2 * x + 1) * (2 * x + 2) * masterKernel x := by
    intro x hx
    rw [pade_double_ibp hx]
    congr 1
    let g2 : ℝ → ℝ := fun u =>
      u ^ (x + 1 / 2) * (1 - u) ^ (x + 1) * (1 - 3 * u) / (1 + u) ^ (2 * x + 3)
    have hig2 : IntervalIntegrable g2 MeasureTheory.volume 0 1 := by
      have hc : ContinuousOn (fun u : ℝ => (1 - 3 * u) / (1 + u) ^ (2 * x + 3)) (Set.Icc 0 1) :=
        ContinuousOn.div (by fun_prop)
          (contOn_one_add_rpow _)
          (fun u hu => ne_of_gt (Real.rpow_pos_of_pos (by linarith [hu.1]) _))
      exact (intervalIntegrable_endpoint_kernel (a := x + 1 / 2) (b := x + 1)
      (by linarith) (by linarith) hc).congr
        (fun u _ => by simp only [g2]; ring)
    have hig2_l : IntervalIntegrable g2 MeasureTheory.volume 0 (1 / 3) :=
      hig2.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
        exact fun u hu => ⟨hu.1, by linarith [hu.2]⟩)
    have hig2_r : IntervalIntegrable g2 MeasureTheory.volume (1 / 3) 1 :=
      hig2.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
        exact fun u hu => ⟨by linarith [hu.1], hu.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals hig2_l hig2_r]
    have himk := masterKernel_integrable hx
    -- Show ∫_{1/3}^1 g2 = ∫_0^{1/3} g2(sigma u) * (4 / (1+3u)^2) by taking e -> 0+
    let g2f : ℝ → ℝ := fun u => g2 (mobiusFold u) * (4 / (1 + 3 * u) ^ 2)
    have hig2f : IntervalIntegrable g2f MeasureTheory.volume 0 (1 / 3) := by
      have hdiff := himk.sub hig2_l
      refine hdiff.congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      have hno := ae_ne_two 0 (1 / 3)
      filter_upwards [hno] with u ⟨h0, h3⟩ hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hu
      have hpt := mobius_fold_pointwise (x := x)
        (lt_of_le_of_ne (le_of_lt hu.1) h0.symm) (lt_of_le_of_ne hu.2 h3)
      simp only [g2f, g2] at hpt ⊢
      linarith
    have hfold : (∫ v in (1 / 3 : ℝ)..1, g2 v) = ∫ u in (0 : ℝ)..(1 / 3 : ℝ), g2f u := by
      have hL : Filter.Tendsto (fun e : ℝ => ∫ v in (1 / 3 : ℝ)..mobiusFold e, g2 v)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ v in (1 / 3 : ℝ)..1, g2 v)) := by
        have hc : ContinuousOn (fun y => ∫ v in (1 / 3 : ℝ)..y, g2 v) (Set.Icc (1 / 3) 1) := by
          have h := intervalIntegral.continuousOn_primitive_interval' hig2_r Set.left_mem_uIcc
          rwa [Set.uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1)] at h
        have h1 : ContinuousWithinAt (fun y => ∫ v in (1 / 3 : ℝ)..y, g2 v)
            (Set.Icc (1 / 3) 1) 1 := hc 1 ⟨by norm_num, le_rfl⟩
        have hmf : Filter.Tendsto mobiusFold (nhdsWithin 0 (Set.Ioi 0))
            (nhdsWithin 1 (Set.Icc (1 / 3) 1)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcm : ContinuousAt mobiusFold 0 := by
              unfold mobiusFold
              exact (continuousAt_const.sub continuousAt_id).div
                (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
            have hval : mobiusFold 0 = 1 := by unfold mobiusFold; norm_num
            simpa [hval] using hcm.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with e he
            simp only [Set.mem_Icc, mobiusFold]
            have h13 : 0 < 1 + 3 * e := by linarith [he.1]
            exact ⟨by rw [le_div_iff₀ h13]; linarith [he.2],
              by rw [div_le_one h13]; linarith [he.1]⟩
        exact h1.tendsto.comp hmf
      have hR : Filter.Tendsto (fun e : ℝ => ∫ u in e..(1 / 3 : ℝ), g2f u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0 : ℝ)..(1 / 3 : ℝ), g2f u)) := by
        have hc : ContinuousOn (fun y => ∫ u in (0 : ℝ)..y, g2f u) (Set.Icc 0 (1 / 3)) := by
          simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] using
            intervalIntegral.continuousOn_primitive_interval' hig2f Set.left_mem_uIcc
        have h0 : ContinuousWithinAt (fun y => ∫ u in (0 : ℝ)..y, g2f u) (Set.Ioi 0) 0 :=
          (hc 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3))
        have hsp : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0),
            (∫ u in (0 : ℝ)..(1 / 3 : ℝ), g2f u) - (∫ u in (0 : ℝ)..e, g2f u) =
              ∫ u in e..(1 / 3 : ℝ), g2f u := by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with e he
          have ha1 : IntervalIntegrable g2f MeasureTheory.volume 0 e :=
            hig2f.mono_set (by
              rw [Set.uIcc_of_le (le_of_lt he.1), Set.uIcc_of_le (by norm_num)]
              exact fun u hu => ⟨hu.1, by linarith [hu.2, he.2]⟩)
          have ha2 : IntervalIntegrable g2f MeasureTheory.volume e (1 / 3) :=
            hig2f.mono_set (by
              rw [Set.uIcc_of_le (le_of_lt he.2), Set.uIcc_of_le (by norm_num)]
              exact fun u hu => ⟨by linarith [hu.1, he.1], hu.2⟩)
          linarith [intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
        have hsub0 : Filter.Tendsto
            (fun e : ℝ => (∫ u in (0 : ℝ)..(1 / 3 : ℝ), g2f u) - (∫ u in (0 : ℝ)..e, g2f u))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((∫ u in (0 : ℝ)..(1 / 3 : ℝ), g2f u) - 0)) :=
          tendsto_const_nhds.sub (by simpa using h0.tendsto)
        rw [sub_zero] at hsub0
        exact hsub0.congr' hsp
      have heq : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (∫ u in e..(1 / 3 : ℝ), g2f u) = ∫ v in (1 / 3 : ℝ)..mobiusFold e, g2 v := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with e he
        have hcv := intervalIntegral.integral_comp_mul_deriv'
          (f := mobiusFold) (f' := fun u => -4 / (1 + 3 * u) ^ 2) (g := g2)
          (a := e) (b := 1 / 3)
          (fun u hu => by
            rw [Set.uIcc_of_le (le_of_lt he.2)] at hu
            exact hasDerivAt_mobiusFold (by linarith [hu.1, he.1]))
          (by
            rw [Set.uIcc_of_le (le_of_lt he.2)]
            refine ContinuousOn.div continuousOn_const (by fun_prop) (fun u hu => ?_)
            exact pow_ne_zero 2 (ne_of_gt (by linarith [hu.1, he.1])))
          (by
            refine ContinuousOn.div (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (by fun_prop)) ?_ ?_
            · refine continuousOn_id.rpow_const (fun v hv => Or.inl (ne_of_gt ?_))
              rcases Set.mem_image _ _ _ |>.mp hv with ⟨u, hu, rfl⟩
              rw [Set.uIcc_of_le (le_of_lt he.2)] at hu
              simp only [mobiusFold]
              exact div_pos (by linarith [hu.2]) (by linarith [hu.1, he.1])
            · refine (continuousOn_const.sub continuousOn_id).rpow_const
                (fun v hv => Or.inl (ne_of_gt (show (0 : ℝ) < 1 - v from ?_)))
              rcases Set.mem_image _ _ _ |>.mp hv with ⟨u, hu, rfl⟩
              rw [Set.uIcc_of_le (le_of_lt he.2)] at hu
              have h13 : 0 < 1 + 3 * u := by linarith [hu.1, he.1]
              have hlt : mobiusFold u < 1 := by
                unfold mobiusFold; rw [div_lt_one h13]; linarith [hu.1, he.1]
              linarith
            · refine (continuousOn_const.add continuousOn_id).rpow_const
                (fun v hv => Or.inl (ne_of_gt (show (0 : ℝ) < 1 + v from ?_)))
              rcases Set.mem_image _ _ _ |>.mp hv with ⟨u, hu, rfl⟩
              rw [Set.uIcc_of_le (le_of_lt he.2)] at hu
              have hgt : 0 < mobiusFold u := by
                unfold mobiusFold; exact div_pos (by linarith [hu.2]) (by linarith [hu.1, he.1])
              linarith
            · intro v hv
              rcases Set.mem_image _ _ _ |>.mp hv with ⟨u, hu, rfl⟩
              rw [Set.uIcc_of_le (le_of_lt he.2)] at hu
              simp only [mobiusFold]
              have : 0 < (1 - u) / (1 + 3 * u) :=
                div_pos (by linarith [hu.2]) (by linarith [hu.1, he.1])
              exact ne_of_gt (Real.rpow_pos_of_pos (by linarith) _))
        have hmf3 : mobiusFold (1 / 3) = 1 / 3 := by unfold mobiusFold; norm_num
        rw [hmf3] at hcv
        rw [intervalIntegral.integral_symm (mobiusFold e) (1 / 3), ← hcv,
          ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        simp only [g2f, Function.comp_apply]; ring
      exact tendsto_nhds_unique hL (hR.congr' heq)
    rw [hfold, ← intervalIntegral.integral_add hig2_l hig2f]
    unfold masterKernel
    refine intervalIntegral.integral_congr_ae ?_
    have hno := ae_ne_two 0 (1 / 3)
    filter_upwards [hno] with u ⟨h0, h3⟩ hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hu
    exact mobius_fold_pointwise
      (lt_of_le_of_ne (le_of_lt hu.1) h0.symm) (lt_of_le_of_ne hu.2 h3)
  -- Helper: strict positivity of integral on (0, 1/3) when integrand > 0 on (0, 1/3)
  have hint_pos : ∀ (h : ℝ → ℝ),
      IntervalIntegrable h MeasureTheory.volume 0 (1 / 3) →
      ContinuousOn h (Set.Ioo 0 (1 / 3)) →
      (∀ u ∈ Set.Ioo (0 : ℝ) (1 / 3), 0 < h u) →
      0 < ∫ u in (0 : ℝ)..(1 / 3 : ℝ), h u := by
    intro h hih hch hpos
    have hu03 : Set.uIoc (0 : ℝ) (1 / 3) = Set.Ioc 0 (1 / 3) :=
      Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 (1 / 3))] h := by
      rw [hu03, Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hno : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ 1 / 3 := MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hno] with u h3 hu
      exact le_of_lt (hpos u ⟨hu.1, lt_of_le_of_ne hu.2 h3⟩)
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hih]
    refine ⟨by norm_num, ?_⟩
    have hsub : Set.Ioo (0 : ℝ) (1 / 3) ⊆ Function.support h ∩ Set.Ioc 0 (1 / 3) :=
      fun u hu => ⟨ne_of_gt (hpos u hu), hu.1, le_of_lt hu.2⟩
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hmk_cont : ∀ x : ℝ,
      ContinuousOn (fun u : ℝ => saddlePhi u ^ (x + 1 / 2) * foldWeight u)
        (Set.Ioo 0 (1 / 3)) := by
    intro x
    refine ContinuousOn.mul ?_ (foldWeight_continuousOn.mono
      (fun u hu => ⟨le_of_lt hu.1, le_of_lt hu.2⟩))
    refine ContinuousOn.rpow_const ?_ (fun u hu =>
      Or.inl (ne_of_gt (saddlePhi_properties hu.1 (by linarith [hu.2])).1))
    unfold saddlePhi
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun u hu => pow_ne_zero 2 (ne_of_gt (by linarith [hu.1])))
  -- Part 2: 0 < masterKernel x
  have hpos : ∀ x : ℝ, -3 / 2 < x → 0 < masterKernel x := by
    intro x hx
    refine hint_pos _ (masterKernel_integrable hx) (hmk_cont x) (fun u hu => ?_)
    exact mul_pos (Real.rpow_pos_of_pos (saddlePhi_properties hu.1 (by linarith [hu.2])).1 _)
      (foldWeight_pos hu.1 hu.2)
  -- Part 4 (and Part 3): strict decay and strict monotonicity
  have hdecay_real : ∀ x d : ℝ, -3 / 2 < x → 0 < d →
      masterKernel (x + d) < (1 / 8 : ℝ) ^ d * masterKernel x := by
    intro x d hx hd
    have hsub : (1 / 8 : ℝ) ^ d * masterKernel x - masterKernel (x + d) =
        ∫ u in (0 : ℝ)..(1 / 3 : ℝ),
          ((1 / 8 : ℝ) ^ d - saddlePhi u ^ d) * (saddlePhi u ^ (x + 1 / 2) * foldWeight u) := by
      simp only [masterKernel]
      have hi1 := (masterKernel_integrable hx).const_mul ((1 / 8 : ℝ) ^ d)
      have hi2 := masterKernel_integrable (x := x + d) (by linarith)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr_ae ?_
      have hno := ae_ne_two 0 (1 / 3)
      filter_upwards [hno] with u ⟨h0, h3⟩ hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hu
      have hp := (saddlePhi_properties (lt_of_le_of_ne (le_of_lt hu.1) h0.symm)
        (by linarith [hu.2])).1
      have hre : saddlePhi u ^ (x + d + 1 / 2) =
          saddlePhi u ^ d * saddlePhi u ^ (x + 1 / 2) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      change (1 / 8 : ℝ) ^ d * (saddlePhi u ^ (x + 1 / 2) * foldWeight u) -
          saddlePhi u ^ (x + d + 1 / 2) * foldWeight u = _
      rw [hre]; ring
    suffices 0 < (1 / 8 : ℝ) ^ d * masterKernel x - masterKernel (x + d) by linarith
    rw [hsub]
    have hint_d : IntervalIntegrable
        (fun u : ℝ => ((1 / 8 : ℝ) ^ d - saddlePhi u ^ d) *
          (saddlePhi u ^ (x + 1 / 2) * foldWeight u)) MeasureTheory.volume 0 (1 / 3) := by
      have hcphi : ContinuousOn (fun u : ℝ => (1 / 8 : ℝ) ^ d - saddlePhi u ^ d)
          (Set.uIcc 0 (1 / 3)) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        refine continuousOn_const.sub (ContinuousOn.rpow_const ?_
          (fun _ _ => Or.inr (le_of_lt hd)))
        unfold saddlePhi
        exact ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun u hu => pow_ne_zero 2 (ne_of_gt (by linarith [hu.1])))
      exact (masterKernel_integrable hx).continuousOn_mul hcphi
    refine hint_pos _ hint_d ?_ (fun u hu => ?_)
    · refine ContinuousOn.mul (continuousOn_const.sub ?_) (hmk_cont x)
      refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr (le_of_lt hd))
      unfold saddlePhi
      exact ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun u hu => pow_ne_zero 2 (ne_of_gt (by linarith [hu.1])))
    · obtain ⟨hp0, hgap, _⟩ := saddlePhi_properties hu.1 (by linarith [hu.2])
      have hlt8 : saddlePhi u < 1 / 8 := by
        have : 0 < (1 - 3 * u) ^ 2 / (8 * (1 + u) ^ 2) := by
          have : 0 < 1 - 3 * u := by linarith [hu.2]
          have : 0 < 1 + u := by linarith [hu.1]
          positivity
        linarith
      exact mul_pos (sub_pos.mpr (Real.rpow_lt_rpow (le_of_lt hp0) hlt8 hd))
        (mul_pos (Real.rpow_pos_of_pos hp0 _) (foldWeight_pos hu.1 hu.2))
  have hmono : ∀ x y : ℝ, -3 / 2 < x → x < y → masterKernel y < masterKernel x := by
    intro x y hx hxy
    have hd : 0 < y - x := sub_pos.mpr hxy
    have h1 := hdecay_real x (y - x) hx hd
    rw [show x + (y - x) = y by ring] at h1
    have h8 : (1 / 8 : ℝ) ^ (y - x) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (le_of_lt hd)
    exact lt_of_lt_of_le h1 (mul_le_of_le_one_left (le_of_lt (hpos x hx)) h8)
  have hdecay : ∀ x : ℝ, -3 / 2 < x → ∀ n : ℕ, 1 ≤ n →
      masterKernel (x + (n : ℝ)) < (1 / 8 : ℝ) ^ n * masterKernel x := by
    intro x hx n hn
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simpa [Real.rpow_natCast] using hdecay_real x (n : ℝ) hx hn'
  -- Part 5: zeros and signs of padeIntegral
  have hsigns : padeIntegral (-1) = 0 ∧ padeIntegral (-1 / 2) = 0 ∧
      (∀ x : ℝ, -3 / 2 < x → x < -1 → 0 < padeIntegral x) ∧
      (∀ x : ℝ, -1 < x → x < -1 / 2 → padeIntegral x < 0) ∧
      (∀ x : ℝ, -1 / 2 < x → 0 < padeIntegral x) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfact (-1) (by norm_num)]; ring
    · rw [hfact (-1 / 2) (by norm_num)]; ring
    · intro x hx1 hx2
      rw [hfact x hx1]
      exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (hpos x hx1)
    · intro x hx1 hx2
      rw [hfact x (by linarith)]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        (hpos x (by linarith))
    · intro x hx1
      rw [hfact x (by linarith)]
      exact mul_pos (mul_pos (by linarith) (by linarith)) (hpos x (by linarith))
  -- Part 6: pole-free recurrence for all x > 1/2
  have hrec_gen : ∀ x : ℝ, 1 / 2 < x → x ≠ 1 → x ≠ 3 / 2 →
      4 * (2 * x + 2) * (2 * x + 1) * masterKernel x +
        2 * (7 * x ^ 2 + 17 * x + 7) * masterKernel (x - 1) -
        x * (2 * x - 1) * masterKernel (x - 2) = 0 := by
    intro x hx hx1 hx32
    have hz := pade_zeilberger_recurrence hx
    rw [hfact x (by linarith), hfact (x - 1) (by linarith), hfact (x - 2) (by linarith)] at hz
    have hfac :
        2 * (2 * x) * (2 * x - 1) * (2 * x - 2) * (2 * x - 3) *
            ((2 * x + 1) * (2 * x + 2) * masterKernel x) +
          (7 * x ^ 2 + 17 * x + 7) * (2 * x - 2) * (2 * x - 3) *
            ((2 * (x - 1) + 1) * (2 * (x - 1) + 2) * masterKernel (x - 1)) -
          x ^ 2 * (2 * x - 1) ^ 2 *
            ((2 * (x - 2) + 1) * (2 * (x - 2) + 2) * masterKernel (x - 2)) =
        x * (2 * x - 1) * (2 * x - 2) * (2 * x - 3) *
          (4 * (2 * x + 2) * (2 * x + 1) * masterKernel x +
            2 * (7 * x ^ 2 + 17 * x + 7) * masterKernel (x - 1) -
            x * (2 * x - 1) * masterKernel (x - 2)) := by ring
    rw [hfac] at hz
    have hne : x * (2 * x - 1) * (2 * x - 2) * (2 * x - 3) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) ?_) ?_
      · intro h; exact hx1 (by linarith)
      · intro h; exact hx32 (by linarith)
    exact (mul_eq_zero.mp hz).resolve_left hne
  -- Continuity of masterKernel on (-3/2, infty) via monotone sandwich.
  have hmk_contAt : ∀ x0 : ℝ, -3 / 2 < x0 → ContinuousAt masterKernel x0 := by
    intro x0 hx0
    let a : ℝ := (x0 - 3 / 2) / 2
    have ha1 : -3 / 2 < a := by simp only [a]; linarith
    have ha2 : a < x0 := by simp only [a]; linarith
    have hbound_int := masterKernel_integrable ha1
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun u => saddlePhi u ^ (a + 1 / 2) * foldWeight u) ?_ ?_ hbound_int ?_
    · filter_upwards [lt_mem_nhds ha2] with x hx
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      exact (masterKernel_integrable (lt_trans ha1 hx)).1.aestronglyMeasurable
    · filter_upwards [lt_mem_nhds ha2] with x hx
      have hno := ae_ne_two 0 (1 / 3)
      filter_upwards [hno] with u ⟨h0, h3⟩ hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hu
      have hu0 : 0 < u := lt_of_le_of_ne (le_of_lt hu.1) h0.symm
      have hu3 : u < 1 / 3 := lt_of_le_of_ne hu.2 h3
      obtain ⟨hp0, hgap, _⟩ := saddlePhi_properties hu0 (by linarith)
      have hp1 : saddlePhi u ≤ 1 := by
        have : 0 ≤ (1 - 3 * u) ^ 2 / (8 * (1 + u) ^ 2) := by positivity
        linarith
      have hfw : 0 ≤ foldWeight u := le_of_lt (foldWeight_pos hu0 hu3)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hp0) _) hfw)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by linarith)) hfw
    · have hno := ae_ne_two 0 (1 / 3)
      filter_upwards [hno] with u ⟨h0, h3⟩ hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hu
      have hp0 := (saddlePhi_properties (lt_of_le_of_ne (le_of_lt hu.1) h0.symm)
        (by linarith [hu.2])).1
      exact (continuousAt_const.rpow (continuousAt_id.add continuousAt_const)
        (Or.inl (ne_of_gt hp0))).mul continuousAt_const
  have hrec_at : ∀ x0 : ℝ, (x0 = 1 ∨ x0 = 3 / 2) →
      4 * (2 * x0 + 2) * (2 * x0 + 1) * masterKernel x0 +
        2 * (7 * x0 ^ 2 + 17 * x0 + 7) * masterKernel (x0 - 1) -
        x0 * (2 * x0 - 1) * masterKernel (x0 - 2) = 0 := by
    intro x0 hx0
    have hx0_gt : (1 / 2 : ℝ) < x0 := by rcases hx0 with rfl | rfl <;> norm_num
    let sfn : ℕ → ℝ := fun k => x0 + 1 / ((k : ℝ) + 4)
    have hseq : Filter.Tendsto sfn Filter.atTop (nhds x0) := by
      have h0 : Filter.Tendsto (fun k : ℕ => 1 / (((k + 3 : ℕ) : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 3)
      have h0' : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) Filter.atTop (nhds 0) :=
        h0.congr (fun k => by push_cast; ring)
      simpa [sfn] using h0'.const_add x0
    have ht0 : Filter.Tendsto (fun k => masterKernel (sfn k)) Filter.atTop
        (nhds (masterKernel x0)) := (hmk_contAt x0 (by linarith)).tendsto.comp hseq
    have ht1 : Filter.Tendsto (fun k => masterKernel (sfn k - 1)) Filter.atTop
        (nhds (masterKernel (x0 - 1))) :=
      (hmk_contAt (x0 - 1) (by linarith)).tendsto.comp (hseq.sub_const 1)
    have ht2 : Filter.Tendsto (fun k => masterKernel (sfn k - 2)) Filter.atTop
        (nhds (masterKernel (x0 - 2))) :=
      (hmk_contAt (x0 - 2) (by linarith)).tendsto.comp (hseq.sub_const 2)
    have hp0 : Filter.Tendsto (fun k => 4 * (2 * sfn k + 2) * (2 * sfn k + 1)) Filter.atTop
        (nhds (4 * (2 * x0 + 2) * (2 * x0 + 1))) :=
      (((hseq.const_mul 2).add_const 2).const_mul 4).mul ((hseq.const_mul 2).add_const 1)
    have hp1 : Filter.Tendsto (fun k => 2 * (7 * sfn k ^ 2 + 17 * sfn k + 7)) Filter.atTop
        (nhds (2 * (7 * x0 ^ 2 + 17 * x0 + 7))) :=
      ((((hseq.pow 2).const_mul 7).add (hseq.const_mul 17)).add_const 7).const_mul 2
    have hp2 : Filter.Tendsto (fun k => sfn k * (2 * sfn k - 1)) Filter.atTop
        (nhds (x0 * (2 * x0 - 1))) := hseq.mul ((hseq.const_mul 2).sub_const 1)
    have hlim := ((hp0.mul ht0).add (hp1.mul ht1)).sub (hp2.mul ht2)
    have hzero : ∀ k : ℕ,
        4 * (2 * sfn k + 2) * (2 * sfn k + 1) * masterKernel (sfn k) +
          2 * (7 * sfn k ^ 2 + 17 * sfn k + 7) * masterKernel (sfn k - 1) -
          sfn k * (2 * sfn k - 1) * masterKernel (sfn k - 2) = 0 := by
      intro k
      have hd : 0 < 1 / ((k : ℝ) + 4) := by positivity
      have hd2 : 1 / ((k : ℝ) + 4) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rcases hx0 with rfl | rfl <;>
        exact hrec_gen (sfn k) (by simp only [sfn]; linarith)
          (by simp only [sfn]; linarith) (by simp only [sfn]; linarith)
    exact tendsto_nhds_unique hlim (by simp only [hzero]; exact tendsto_const_nhds)
  have hrec : ∀ x : ℝ, 1 / 2 < x →
      4 * (2 * x + 2) * (2 * x + 1) * masterKernel x +
        2 * (7 * x ^ 2 + 17 * x + 7) * masterKernel (x - 1) -
        x * (2 * x - 1) * masterKernel (x - 2) = 0 := by
    intro x hx
    by_cases hx1 : x = 1
    · exact hrec_at x (Or.inl hx1)
    · by_cases hx32 : x = 3 / 2
      · exact hrec_at x (Or.inr hx32)
      · exact hrec_gen x hx hx1 hx32
  exact ⟨hfact, hpos, hmono, hdecay, hsigns, hrec⟩

/-! ## Section 4: Closed-form evaluation of the full one-parameter shifted continuum `A_s` -/

private noncomputable def shiftMinimalSol (s : ℝ) : ℕ → ℝ
  | 0 => -(1 / 2 : ℝ) * masterKernel (s - 1)
  | n + 1 => (-2 : ℝ) ^ n *
      (∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
      masterKernel ((n : ℝ) + s)

private theorem shiftMinimalSol_isSol {s : ℝ} (hs : -1 / 2 < s) :
    IsShiftRecurrenceSol s (shiftMinimalSol s) := by
  have hrec := master_kernel_factorization_and_recurrence.2.2.2.2.2
  intro n
  cases n with
  | zero =>
    have h1 := hrec (s + 1) (by linarith)
    simp only [shiftMinimalSol, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      Nat.cast_zero, Nat.cast_one, zero_add, pow_zero, pow_one, shiftCoeffA, shiftCoeffB]
    rw [show s + 1 - 1 = s by ring, show s + 1 - 2 = s - 1 by ring] at h1
    rw [show (1 : ℝ) + s = s + 1 by ring]
    linear_combination -((s + 1) * (2 * s + 1)) * h1
  | succ m =>
    let x : ℝ := (m : ℝ) + 2 + s
    have hx : 1 / 2 < x := by simp only [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmrec := hrec x hx
    let P : ℝ := ∏ k ∈ Finset.range (m + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)
    have hsm2 : shiftMinimalSol s (m + 3) = (-2 : ℝ) ^ (m + 2) *
        (P * ((2 * (x - 1) + 1) * (2 * (x - 1) + 2)) * ((2 * x + 1) * (2 * x + 2))) *
        masterKernel x := by
      simp only [shiftMinimalSol, P, x]
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    have hsm1 : shiftMinimalSol s (m + 2) = (-2 : ℝ) ^ (m + 1) *
        (P * ((2 * (x - 1) + 1) * (2 * (x - 1) + 2))) * masterKernel (x - 1) := by
      simp only [shiftMinimalSol, P, x]
      rw [Finset.prod_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      have hx1 : (m : ℝ) + 1 + s = (m : ℝ) + 2 + s - 1 := by ring
      rw [hx1]
    have hsm0 : shiftMinimalSol s (m + 1) = (-2 : ℝ) ^ m * P * masterKernel (x - 2) := by
      simp only [shiftMinimalSol, P, x]
      congr 2; ring
    rw [hsm2, hsm1, hsm0]
    have ha : shiftCoeffA s (m + 2) = 7 * x ^ 2 + 17 * x + 7 := by
      simp only [shiftCoeffA, x, Nat.cast_add, Nat.cast_ofNat]
    have hb : shiftCoeffB s (m + 2) = 2 * x ^ 2 * (2 * x - 1) ^ 2 := by
      simp only [shiftCoeffB, x, Nat.cast_add, Nat.cast_ofNat]
    rw [ha, hb, show (-2 : ℝ) ^ (m + 2) = 4 * (-2 : ℝ) ^ m by ring,
      show (-2 : ℝ) ^ (m + 1) = -2 * (-2 : ℝ) ^ m by ring]
    linear_combination (-2 : ℝ) ^ m * P * (2 * x - 1) * (2 * x) * hmrec

private theorem shiftMinimalSol_eq_remainder {s : ℝ} (hs : -1 / 2 < s) (n : ℕ) :
    shiftMinimalSol s n = (1 / 2 : ℝ) * masterKernel (s - 1) *
      (continuumValue s * convDenAux (shiftCoeffA s) (shiftCoeffB s) n -
        convNumAux (shiftCoeffA s) (shiftCoeffB s) n) := by
  let R : ℕ → ℝ := fun k => (1 / 2 : ℝ) * masterKernel (s - 1) *
    (continuumValue s * convDenAux (shiftCoeffA s) (shiftCoeffB s) k -
      convNumAux (shiftCoeffA s) (shiftCoeffB s) k)
  have hR : IsShiftRecurrenceSol s R := by
    intro k
    simp only [R, convDenAux, convNumAux]
    ring
  refine rec_sol_unique s (shiftMinimalSol_isSol hs) hR ?_ ?_ n
  · simp only [shiftMinimalSol, R, convDenAux, convNumAux]; ring
  · have hmk : masterKernel (s - 1) ≠ 0 :=
      ne_of_gt (master_kernel_factorization_and_recurrence.2.1 (s - 1) (by linarith))
    simp only [shiftMinimalSol, R, convDenAux, convNumAux, continuumValue, shiftCoeffA,
      Finset.prod_range_one, Nat.cast_zero, zero_add, pow_zero]
    field_simp [hmk]; ring

private theorem shiftMinimalSol_sign_and_abs {s : ℝ} (hs : -1 / 2 < s) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * shiftMinimalSol s (n + 1) ∧
      (-1 : ℝ) ^ n * shiftMinimalSol s (n + 1) =
        (2 : ℝ) ^ n *
          (∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
          masterKernel ((n : ℝ) + s) := by
  have heq : (-1 : ℝ) ^ n * shiftMinimalSol s (n + 1) =
      (2 : ℝ) ^ n *
        (∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
        masterKernel ((n : ℝ) + s) := by
    simp only [shiftMinimalSol]
    rw [show (-1 : ℝ) ^ n * ((-2 : ℝ) ^ n *
        (∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
        masterKernel ((n : ℝ) + s)) =
      ((-1 : ℝ) * (-2 : ℝ)) ^ n *
        (∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
        masterKernel ((n : ℝ) + s) by rw [mul_pow]; ring]
    norm_num
  refine ⟨?_, heq⟩
  rw [heq]
  refine mul_pos (mul_pos (by positivity) ?_)
    (master_kernel_factorization_and_recurrence.2.1 ((n : ℝ) + s)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  refine Finset.prod_pos (fun k _ => ?_)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact mul_pos (by linarith) (by linarith)

private theorem shift_tn_add {s : ℝ} (hs : -1 / 2 < s) (n : ℕ) :
    let Mabs : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * shiftMinimalSol s (m + 1)
    let Q : ℕ → ℝ := convDen (shiftCoeffA s) (shiftCoeffB s)
    Q (n + 1) / Mabs (n + 1) + Q n / Mabs n =
      masterKernel (s - 1) /
        ((8 : ℝ) ^ (n + 1) *
          (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
          masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) := by
  intro Mabs Q
  have hw := wronskian_sol s (shiftMinimalSol_isSol hs) (convDenAux_isSol s) (n + 1)
  have hinit : shiftMinimalSol s 1 * convDenAux (shiftCoeffA s) (shiftCoeffB s) 0 -
      shiftMinimalSol s 0 * convDenAux (shiftCoeffA s) (shiftCoeffB s) 1 =
      (1 / 2 : ℝ) * masterKernel (s - 1) := by
    simp only [shiftMinimalSol, convDenAux]; ring
  rw [hinit, shift_prod_b_eq] at hw
  obtain ⟨hm1_pos, hm1_eq⟩ := shiftMinimalSol_sign_and_abs hs (n + 1)
  obtain ⟨hm0_pos, hm0_eq⟩ := shiftMinimalSol_sign_and_abs hs n
  have hsm1 : shiftMinimalSol s (n + 2) = (-1 : ℝ) ^ (n + 1) * Mabs (n + 1) := by
    simp only [Mabs, ← mul_assoc, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by ring,
      pow_mul]; norm_num
  have hsm0 : shiftMinimalSol s (n + 1) = (-1 : ℝ) ^ n * Mabs n := by
    simp only [Mabs, ← mul_assoc, ← pow_add, show n + n = 2 * n by ring, pow_mul]; norm_num
  rw [hsm1, hsm0] at hw
  have hsum : Mabs (n + 1) * Q n + Mabs n * Q (n + 1) =
      (1 / 2 : ℝ) * masterKernel (s - 1) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) *
        (∏ k ∈ Finset.range (n + 1),
          (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) ^ 2 := by
    have hsign : (-1 : ℝ) ^ (n + 1) * Mabs (n + 1) * Q n - (-1 : ℝ) ^ n * Mabs n * Q (n + 1) =
        (-1 : ℝ) ^ (n + 1) * (Mabs (n + 1) * Q n + Mabs n * Q (n + 1)) := by
      rw [pow_succ]; ring
    have hw' : (-1 : ℝ) ^ (n + 1) * (Mabs (n + 1) * Q n + Mabs n * Q (n + 1)) =
        (-1 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) * masterKernel (s - 1) *
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) *
          (∏ k ∈ Finset.range (n + 1),
            (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) ^ 2) := by
      rw [← hsign]; simp only [Q, convDen]; linear_combination hw
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hw'
  let P : ℝ := ∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)
  have hP_pos : 0 < P := Finset.prod_pos (fun k _ => by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact mul_pos (by linarith) (by linarith))
  have hdiv : Q (n + 1) / Mabs (n + 1) + Q n / Mabs n =
      (Mabs (n + 1) * Q n + Mabs n * Q (n + 1)) / (Mabs (n + 1) * Mabs n) := by
    rw [div_add_div _ _ (ne_of_gt hm1_pos) (ne_of_gt hm0_pos)]; ring
  rw [hdiv, hsum]
  dsimp only [Mabs]
  rw [hm1_eq, hm0_eq, Finset.prod_range_succ _ (n + 1)]
  change (1 / 2 : ℝ) * masterKernel (s - 1) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * P ^ 2 /
      ((2 : ℝ) ^ (n + 1) *
        (P * ((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2))) *
        masterKernel (((n + 1 : ℕ) : ℝ) + s) *
        ((2 : ℝ) ^ n * P * masterKernel ((n : ℝ) + s))) = _
  have hz : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = 1 / (2 : ℝ) ^ (n + 1) := by
    rw [zpow_neg, zpow_natCast, one_div]
  have h8 : (8 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    calc (2 : ℝ) ^ (3 * (n + 1)) = (2 : ℝ) ^ ((n + 1) + (n + 1) + n + 1) := by congr 1; omega
      _ = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * 2 := by
        simp only [pow_add, pow_one]
  have hmk1 := ne_of_gt (master_kernel_factorization_and_recurrence.2.1
    (((n + 1 : ℕ) : ℝ) + s) (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))
  have hmk0 := ne_of_gt (master_kernel_factorization_and_recurrence.2.1
    ((n : ℝ) + s) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hl1 : 2 * (((n + 1 : ℕ) : ℝ) + s) + 1 ≠ 0 := by
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  have hl2 : 2 * (((n + 1 : ℕ) : ℝ) + s) + 2 ≠ 0 := by
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  have h2n1 : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hz, h8]
  field_simp [ne_of_gt hP_pos, hmk1, hmk0, hl1, hl2, h2n1, h2n]

private theorem shift_error_formula {s : ℝ} (hs : -1 / 2 < s) (n : ℕ) :
    (-1 : ℝ) ^ n * (continuumValue s - evalCF (shiftCoeffA s) (shiftCoeffB s) n) =
      2 * ((-1 : ℝ) ^ n * shiftMinimalSol s (n + 1)) /
        (masterKernel (s - 1) * convDen (shiftCoeffA s) (shiftCoeffB s) n) := by
  have ha : ∀ i, 1 ≤ i → 0 < shiftCoeffA s i := fun _ hi => shiftCoeffA_pos hs hi
  have hb : ∀ i, 1 ≤ i → 0 ≤ shiftCoeffB s i := fun _ hi => le_of_lt (shiftCoeffB_pos hs hi)
  obtain ⟨hq, heval, _⟩ := euler_wallis_identity ha hb n
  have hrem := shiftMinimalSol_eq_remainder hs (n + 1)
  have hmk : masterKernel (s - 1) ≠ 0 :=
    ne_of_gt (master_kernel_factorization_and_recurrence.2.1 (s - 1) (by linarith))
  rw [heval, hrem]
  simp only [convNum, convDen] at hq ⊢
  field_simp [hmk, ne_of_gt hq]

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
  obtain ⟨hfact, hpos, _, hdecay, _, hrec⟩ := master_kernel_factorization_and_recurrence
  have hsingle : ∀ s : ℝ, 1 / 2 < s →
      continuumValue s = s * (2 * s - 1) * masterKernel (s - 2) / (2 * masterKernel (s - 1)) := by
    intro s hs
    have hr := hrec s hs
    have hmk : masterKernel (s - 1) ≠ 0 := ne_of_gt (hpos (s - 1) (by linarith))
    unfold continuumValue
    rw [eq_div_iff (mul_ne_zero (by norm_num) hmk)]
    have h1 : 2 * (2 * s + 1) * (2 * s + 2) * masterKernel s / masterKernel (s - 1) *
        (2 * masterKernel (s - 1)) =
        4 * (2 * s + 2) * (2 * s + 1) * masterKernel s := by field_simp [hmk]; ring
    linear_combination hr + h1
  have hjform : ∀ s : ℝ, -1 / 2 < s → s ≠ 0 → s ≠ 1 / 2 →
      continuumValue s =
        7 * s ^ 2 + 17 * s + 7 + 4 * s * (2 * s - 1) * padeIntegral s / padeIntegral (s - 1) := by
    intro s hs hs0 hs12
    rw [hfact s (by linarith), hfact (s - 1) (by linarith)]
    have hmk : masterKernel (s - 1) ≠ 0 := ne_of_gt (hpos (s - 1) (by linarith))
    have h1 : 2 * (s - 1) + 1 ≠ 0 := by intro h; exact hs12 (by linarith)
    have h2 : 2 * (s - 1) + 2 ≠ 0 := by intro h; exact hs0 (by linarith)
    unfold continuumValue
    congr 1
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) hmk)]
    have hc : 2 * (2 * s + 1) * (2 * s + 2) * masterKernel s / masterKernel (s - 1) *
        ((2 * (s - 1) + 1) * (2 * (s - 1) + 2) * masterKernel (s - 1)) =
        2 * (2 * s + 1) * (2 * s + 2) * masterKernel s *
          ((2 * (s - 1) + 1) * (2 * (s - 1) + 2)) := by field_simp [hmk]
    rw [hc]; ring
  have hboundary : ∀ n : ℕ, evalCF (shiftCoeffA (-1 / 2)) (shiftCoeffB (-1 / 2)) n = 1 / 4 := by
    intro n
    have hb1 : shiftCoeffB (-1 / 2) 1 = 0 := by unfold shiftCoeffB; norm_num
    have ha0 : shiftCoeffA (-1 / 2) 0 = 1 / 4 := by unfold shiftCoeffA; norm_num
    cases n with
    | zero => simp [evalCF, evalCFTail, ha0]
    | succ k => simp [evalCF, evalCFTail, ha0, hb1]
  refine ⟨?_, hjform, hsingle, hboundary⟩
  intro s hs
  have ha : ∀ i, 1 ≤ i → 0 < shiftCoeffA s i := fun _ hi => shiftCoeffA_pos hs hi
  have hb : ∀ i, 1 ≤ i → 0 ≤ shiftCoeffB s i := fun _ hi => le_of_lt (shiftCoeffB_pos hs hi)
  have hVpos : 0 < continuumValue s := by
    simp only [continuumValue]
    have hpoly : 0 < 7 * s ^ 2 + 17 * s + 7 := by
      by_cases hs0 : s ≤ 0
      · nlinarith
      · nlinarith
    have h2 : 0 < 2 * (2 * s + 1) * (2 * s + 2) * masterKernel s / masterKernel (s - 1) := by
      have : 0 < 2 * s + 1 := by linarith
      have : 0 < 2 * s + 2 := by linarith
      have := hpos s (by linarith)
      have := hpos (s - 1) (by linarith)
      positivity
    linarith
  have halt : ∀ n : ℕ,
      0 < (-1 : ℝ) ^ n * (continuumValue s - evalCF (shiftCoeffA s) (shiftCoeffB s) n) := by
    intro n
    rw [shift_error_formula hs n]
    have hm := (shiftMinimalSol_sign_and_abs hs n).1
    have hq := (euler_wallis_identity ha hb n).1
    have hmk := hpos (s - 1) (by linarith)
    positivity
  -- Convergence via geometric O(8^{-n}) decay of shift_error_formula using Q(n+1)/Mabs(n+1)
  have htend : Filter.Tendsto (evalCF (shiftCoeffA s) (shiftCoeffB s))
      Filter.atTop (nhds (continuumValue s)) := by
    -- Coarse lower bound: Q(n+1) / Mabs(n+1) -> +infty since masterKernel (n+s) <= 8^{-n} K_+(s)
    -- In fact Q(n) >= (2*(n+s))^0 and from shift_tn_add, max(t_{n+1}, t_n) >= r_{n+1}/2,
    -- and even directly: |V(s) - evalCF n| < |evalCF (n+1) - evalCF n| and t_{n+1} + t_n = r_{n+1}
    let Mabs : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * shiftMinimalSol s (m + 1)
    let Q : ℕ → ℝ := convDen (shiftCoeffA s) (shiftCoeffB s)
    let cf : ℕ → ℝ := evalCF (shiftCoeffA s) (shiftCoeffB s)
    have herr_abs : ∀ n : ℕ, |cf n - continuumValue s| =
        2 * Mabs n / (masterKernel (s - 1) * Q n) := by
      intro n
      have hf := shift_error_formula hs n
      have hpos_rhs : 0 < 2 * Mabs n / (masterKernel (s - 1) * Q n) := by
        have := (shiftMinimalSol_sign_and_abs hs n).1
        have := (euler_wallis_identity ha hb n).1
        have := hpos (s - 1) (by linarith)
        positivity
      calc |cf n - continuumValue s|
          = |(-1 : ℝ) ^ n * (continuumValue s - cf n)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
        _ = 2 * Mabs n / (masterKernel (s - 1) * Q n) := by
            rw [hf, abs_of_pos hpos_rhs]
    -- Using Q(n+1) >= a_s(n+1) Q(n) and Mabs(n+1) < (2*(2n+2s+3)*(2n+2s+4)/8) * Mabs(n):
    -- Lower bound via strict monotonicity t_n < t_{n+1}, giving 2 * t_{n+1} > t_{n+1} + t_n:
    -- Ratio bound t_{n+1} >= t_n via a_s(n+1) and 8^{-1} decay of masterKernel
    --   Q(n+1) / Q(n) >= a_s(n+1) > |M_s(n+2)| / |M_s(n+1)|, hence t_{n+1} > t_n and
    --   2 * t_{n+1} > r_{n+1}, yielding O(n^2 * 8^(-n)) decay.
    have hratio : ∀ n : ℕ, 2 ≤ n → Q n / Mabs n ≤ Q (n + 1) / Mabs (n + 1) := by
      intro n hn
      have hq_step : shiftCoeffA s (n + 1) * Q n ≤ Q (n + 1) := by
        simp only [Q, convDen, convDenAux]
        have hb' := hb (n + 1) (by omega)
        have hq0 : 0 ≤ convDenAux (shiftCoeffA s) (shiftCoeffB s) n :=
          le_of_lt (convDenAux_pos ha hb (n - 1) |> fun h => by
            rwa [show n - 1 + 1 = n by omega] at h)
        nlinarith
      obtain ⟨hm0_pos, hm0_eq⟩ := shiftMinimalSol_sign_and_abs hs n
      obtain ⟨hm1_pos, hm1_eq⟩ := shiftMinimalSol_sign_and_abs hs (n + 1)
      have hmk_dec : masterKernel (((n + 1 : ℕ) : ℝ) + s) <
          (1 / 8 : ℝ) * masterKernel ((n : ℝ) + s) := by
        have hd := hdecay ((n : ℝ) + s) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 1 le_rfl
        simpa [Nat.cast_add, Nat.cast_one, add_right_comm, add_assoc] using hd
      have hm_step : Mabs (n + 1) ≤
          (1 / 4 : ℝ) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) *
            (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) * Mabs n := by
        change (-1 : ℝ) ^ (n + 1) * shiftMinimalSol s (n + 2) ≤ _
        rw [hm1_eq, Finset.prod_range_succ]
        have hbase : 0 < (2 : ℝ) ^ n *
            (∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) := by
          refine mul_pos (by positivity) (Finset.prod_pos fun k _ => ?_)
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          exact mul_pos (by linarith) (by linarith)
        have hl : 0 < (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) *
            (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) := by
          have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          exact mul_pos (by linarith) (by linarith)
        have hle1 : (2 : ℝ) ^ (n + 1) *
            ((∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
              ((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2))) *
            masterKernel (((n + 1 : ℕ) : ℝ) + s) ≤
            (2 : ℝ) ^ (n + 1) *
            ((∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
              ((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2))) *
            ((1 / 8 : ℝ) * masterKernel ((n : ℝ) + s)) := by
          have hPnn : 0 ≤ ∏ k ∈ Finset.range (n + 1),
              (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2) :=
            Finset.prod_nonneg (fun k _ => le_of_lt (mul_pos
              (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (by linarith [Nat.cast_nonneg (α := ℝ) k])))
          exact mul_le_mul_of_nonneg_left (le_of_lt hmk_dec)
            (mul_nonneg (by positivity) (mul_nonneg hPnn (le_of_lt hl)))
        have hrew : (2 : ℝ) ^ (n + 1) *
            ((∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + s) + 1) * (2 * ((k : ℝ) + s) + 2)) *
              ((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2))) *
            ((1 / 8 : ℝ) * masterKernel ((n : ℝ) + s)) =
            (1 / 4 : ℝ) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) *
              (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) * Mabs n := by
          change _ = _ * ((-1 : ℝ) ^ n * shiftMinimalSol s (n + 1))
          rw [hm0_eq, pow_succ]; ring
        exact hrew ▸ hle1
      have hcmp : (1 / 4 : ℝ) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) *
          (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) ≤ shiftCoeffA s (n + 1) := by
        let y : ℝ := ((n + 1 : ℕ) : ℝ) + s
        have hy : (5 / 2 : ℝ) < y := by
          have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
          simp only [y, Nat.cast_add, Nat.cast_one]; linarith
        change (1 / 4 : ℝ) * (2 * y + 1) * (2 * y + 2) ≤ 7 * y ^ 2 + 17 * y + 7
        nlinarith
      rw [div_le_div_iff₀ hm0_pos hm1_pos]
      have hqn : 0 < Q n := (euler_wallis_identity ha hb n).1
      calc Q n * Mabs (n + 1)
          ≤ Q n * ((1 / 4 : ℝ) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) *
              (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) * Mabs n) :=
            mul_le_mul_of_nonneg_left hm_step (le_of_lt hqn)
        _ ≤ Q n * (shiftCoeffA s (n + 1) * Mabs n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcmp (le_of_lt hm0_pos))
              (le_of_lt hqn)
        _ = shiftCoeffA s (n + 1) * Q n * Mabs n := by ring
        _ ≤ Q (n + 1) * Mabs n := mul_le_mul_of_nonneg_right hq_step (le_of_lt hm0_pos)
    -- Exponential squeeze via 2 * (Q_{n+1} / Mabs_{n+1}) >= r_{n+1} and 8^{-n} decay of K_+
    have hzero : Filter.Tendsto (fun n : ℕ => |cf (n + 1) - continuumValue s|)
        Filter.atTop (nhds 0) := by
      let C : ℝ := 4 * masterKernel s ^ 2 / masterKernel (s - 1) ^ 2 * (4 * (|s| + 3) ^ 2)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (f := fun n => |cf (n + 1) - continuumValue s|)
        (g := fun n => C * (1 / 2 : ℝ) ^ n) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have htn := shift_tn_add hs n
        have h2t : masterKernel (s - 1) /
            ((8 : ℝ) ^ (n + 1) *
              (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
              masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) ≤
            2 * (Q (n + 1) / Mabs (n + 1)) := by linarith [hratio n hn]
        have hd1 : masterKernel (((n + 1 : ℕ) : ℝ) + s) <
            (1 / 8 : ℝ) ^ (n + 1) * masterKernel s := by
          simpa [add_comm] using hdecay s (by linarith) (n + 1) (by omega)
        have hd0 : masterKernel ((n : ℝ) + s) < (1 / 8 : ℝ) ^ n * masterKernel s := by
          simpa [add_comm] using hdecay s (by linarith) n (by omega)
        have hmk_s := hpos s (by linarith)
        have hmk_sm1 := hpos (s - 1) (by linarith)
        have hmk1 := hpos (((n + 1 : ℕ) : ℝ) + s)
          (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
        have hmk0 := hpos ((n : ℝ) + s) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hl1 : 0 < 2 * (((n + 1 : ℕ) : ℝ) + s) + 1 := by
          have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
        have hl2 : 0 < 2 * (((n + 1 : ℕ) : ℝ) + s) + 2 := by
          have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
        have hm1 := (shiftMinimalSol_sign_and_abs hs (n + 1)).1
        have hq1 : 0 < Q (n + 1) := (euler_wallis_identity ha hb (n + 1)).1
        have hposD : 0 < (8 : ℝ) ^ (n + 1) *
            (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
            masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s) :=
          mul_pos (mul_pos (mul_pos (mul_pos (by positivity) hl1) hl2) hmk1) hmk0
        have hinv : Mabs (n + 1) / Q (n + 1) ≤
            2 * ((8 : ℝ) ^ (n + 1) *
              (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
              masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) /
              masterKernel (s - 1) := by
          rw [div_le_div_iff₀ hq1 hmk_sm1]
          have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hposD).mp h2t) (le_of_lt hm1)
          have hc : 2 * (Q (n + 1) / Mabs (n + 1)) *
              ((8 : ℝ) ^ (n + 1) *
                (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
                masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) *
              Mabs (n + 1) =
              2 * ((8 : ℝ) ^ (n + 1) *
                (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
                masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) *
              Q (n + 1) := by
            rw [div_eq_mul_inv]
            have hcan : (Mabs (n + 1))⁻¹ * Mabs (n + 1) = 1 :=
              inv_mul_cancel₀ (ne_of_gt hm1)
            linear_combination 2 * ((8 : ℝ) ^ (n + 1) *
              (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
              masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) *
              Q (n + 1) * hcan
          linarith
        have hpmk : masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s) ≤
            (1 / 8 : ℝ) ^ (n + 1) * (1 / 8 : ℝ) ^ n * masterKernel s ^ 2 := by
          calc masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)
              ≤ ((1 / 8 : ℝ) ^ (n + 1) * masterKernel s) * ((1 / 8 : ℝ) ^ n * masterKernel s) :=
                mul_le_mul (le_of_lt hd1) (le_of_lt hd0) (le_of_lt hmk0) (by positivity)
            _ = _ := by ring
        have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
        have hpoly : (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) ≤
            4 * (|s| + 3) ^ 2 * (4 : ℝ) ^ n := by
          have hs_le : s ≤ |s| := le_abs_self s
          have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have hf1 : 2 * (((n + 1 : ℕ) : ℝ) + s) + 1 ≤ 2 * (|s| + 3) * (2 : ℝ) ^ n := by
            simp only [Nat.cast_add, Nat.cast_one]; nlinarith [abs_nonneg s]
          have hf2 : 2 * (((n + 1 : ℕ) : ℝ) + s) + 2 ≤ 2 * (|s| + 3) * (2 : ℝ) ^ n := by
            simp only [Nat.cast_add, Nat.cast_one]; nlinarith [abs_nonneg s]
          calc (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2)
              ≤ (2 * (|s| + 3) * (2 : ℝ) ^ n) * (2 * (|s| + 3) * (2 : ℝ) ^ n) :=
                mul_le_mul hf1 hf2 (le_of_lt hl2)
                  (mul_nonneg (by linarith [abs_nonneg s]) (by positivity))
            _ = 4 * (|s| + 3) ^ 2 * (4 : ℝ) ^ n := by
                rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
                  rw [← mul_pow]; norm_num]; ring
        have h8c : (8 : ℝ) ^ (n + 1) * (1 / 8 : ℝ) ^ (n + 1) = 1 := by
          rw [← mul_pow]; norm_num
        have h48 : (4 : ℝ) ^ n * (1 / 8 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        rw [herr_abs (n + 1)]
        calc 2 * Mabs (n + 1) / (masterKernel (s - 1) * Q (n + 1))
            = (2 / masterKernel (s - 1)) * (Mabs (n + 1) / Q (n + 1)) := by ring
          _ ≤ (2 / masterKernel (s - 1)) *
              (2 * ((8 : ℝ) ^ (n + 1) *
                (2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2) *
                masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) /
                masterKernel (s - 1)) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (4 / masterKernel (s - 1) ^ 2) * ((8 : ℝ) ^ (n + 1) *
                ((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2))) *
              (masterKernel (((n + 1 : ℕ) : ℝ) + s) * masterKernel ((n : ℝ) + s)) := by ring
          _ ≤ (4 / masterKernel (s - 1) ^ 2) * ((8 : ℝ) ^ (n + 1) *
                ((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2))) *
              ((1 / 8 : ℝ) ^ (n + 1) * (1 / 8 : ℝ) ^ n * masterKernel s ^ 2) :=
              mul_le_mul_of_nonneg_left hpmk (by positivity)
          _ = (4 * masterKernel s ^ 2 / masterKernel (s - 1) ^ 2) *
              ((8 : ℝ) ^ (n + 1) * (1 / 8 : ℝ) ^ (n + 1)) *
              (((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2)) *
                (1 / 8 : ℝ) ^ n) := by ring
          _ = (4 * masterKernel s ^ 2 / masterKernel (s - 1) ^ 2) *
              (((2 * (((n + 1 : ℕ) : ℝ) + s) + 1) * (2 * (((n + 1 : ℕ) : ℝ) + s) + 2)) *
                (1 / 8 : ℝ) ^ n) := by rw [h8c, mul_one]
          _ ≤ (4 * masterKernel s ^ 2 / masterKernel (s - 1) ^ 2) *
              ((4 * (|s| + 3) ^ 2 * (4 : ℝ) ^ n) * (1 / 8 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (by positivity))
                (by positivity)
          _ = C * (1 / 2 : ℝ) ^ n := by
              simp only [C]; rw [mul_assoc (4 * (|s| + 3) ^ 2), h48]; ring
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
    have hshift : Filter.Tendsto (fun n : ℕ => cf (n + 1))
        Filter.atTop (nhds (continuumValue s)) := by
      rw [Metric.tendsto_atTop] at hzero ⊢
      intro e he
      obtain ⟨N, hN⟩ := hzero e he
      refine ⟨N, fun n hn => ?_⟩
      simpa [Real.dist_eq] using hN n hn
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  -- Strict monotone even/odd bracketing from Euler-Wallis two-step difference
  have hdiff1 : ∀ n : ℕ,
      evalCF (shiftCoeffA s) (shiftCoeffB s) (n + 1) -
        evalCF (shiftCoeffA s) (shiftCoeffB s) n =
      (-1 : ℝ) ^ n * (∏ k ∈ Finset.range (n + 1), shiftCoeffB s (k + 1)) /
        (convDen (shiftCoeffA s) (shiftCoeffB s) (n + 1) *
          convDen (shiftCoeffA s) (shiftCoeffB s) n) := by
    intro n
    obtain ⟨hq0, he0, _⟩ := euler_wallis_identity ha hb n
    obtain ⟨hq1, he1, hw1⟩ := euler_wallis_identity ha hb (n + 1)
    rw [he1, he0, div_sub_div _ _ (ne_of_gt hq1) (ne_of_gt hq0)]
    have hw1' : convNum (shiftCoeffA s) (shiftCoeffB s) (n + 1) *
          convDen (shiftCoeffA s) (shiftCoeffB s) n -
        convDen (shiftCoeffA s) (shiftCoeffB s) (n + 1) *
          convNum (shiftCoeffA s) (shiftCoeffB s) n =
        (-1 : ℝ) ^ n * ∏ k ∈ Finset.range (n + 1), shiftCoeffB s (k + 1) := by
      rw [show (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n by rw [pow_succ, pow_succ]; ring] at hw1
      simp only [convNum, convDen]; linarith
    rw [hw1']
  have hbrack : ∀ m : ℕ,
      evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m) <
        evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * (m + 1)) ∧
      evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m) < continuumValue s ∧
      continuumValue s < evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m + 1) ∧
      evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * (m + 1) + 1) <
        evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m + 1) := by
    -- Two-step monotonicity via Euler-Wallis identity for P_{n+2}/Q_{n+2} - P_n/Q_n
    have hdiff2 : ∀ n : ℕ,
        evalCF (shiftCoeffA s) (shiftCoeffB s) (n + 2) -
          evalCF (shiftCoeffA s) (shiftCoeffB s) n =
        (-1 : ℝ) ^ n * shiftCoeffA s (n + 2) *
          (∏ k ∈ Finset.range (n + 1), shiftCoeffB s (k + 1)) /
          (convDen (shiftCoeffA s) (shiftCoeffB s) (n + 2) *
            convDen (shiftCoeffA s) (shiftCoeffB s) n) := by
      intro n
      have hd1 := hdiff1 n
      have hd2 := hdiff1 (n + 1)
      have hq0 := (euler_wallis_identity ha hb n).1
      have hq1 := (euler_wallis_identity ha hb (n + 1)).1
      have hq2 := (euler_wallis_identity ha hb (n + 2)).1
      have hqrec : convDen (shiftCoeffA s) (shiftCoeffB s) (n + 2) =
          shiftCoeffA s (n + 2) * convDen (shiftCoeffA s) (shiftCoeffB s) (n + 1) +
            shiftCoeffB s (n + 2) * convDen (shiftCoeffA s) (shiftCoeffB s) n := rfl
      calc evalCF (shiftCoeffA s) (shiftCoeffB s) (n + 2) -
              evalCF (shiftCoeffA s) (shiftCoeffB s) n
          = (evalCF (shiftCoeffA s) (shiftCoeffB s) (n + 2) -
              evalCF (shiftCoeffA s) (shiftCoeffB s) (n + 1)) +
            (evalCF (shiftCoeffA s) (shiftCoeffB s) (n + 1) -
              evalCF (shiftCoeffA s) (shiftCoeffB s) n) := by ring
        _ = _ := by
          rw [hd2, hd1, Finset.prod_range_succ, pow_succ]
          field_simp [ne_of_gt hq0, ne_of_gt hq1, ne_of_gt hq2]
          rw [hqrec]; ring
    intro m
    have hpe : 0 < ∏ k ∈ Finset.range (2 * m + 1), shiftCoeffB s (k + 1) :=
      Finset.prod_pos fun k _ => shiftCoeffB_pos hs (by omega)
    have hpo : 0 < ∏ k ∈ Finset.range (2 * m + 2), shiftCoeffB s (k + 1) :=
      Finset.prod_pos fun k _ => shiftCoeffB_pos hs (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd := hdiff2 (2 * m)
      rw [show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul] at hd
      have hpos2 : 0 < shiftCoeffA s (2 * m + 2) *
          (∏ k ∈ Finset.range (2 * m + 1), shiftCoeffB s (k + 1)) /
          (convDen (shiftCoeffA s) (shiftCoeffB s) (2 * m + 2) *
            convDen (shiftCoeffA s) (shiftCoeffB s) (2 * m)) :=
        div_pos (mul_pos (shiftCoeffA_pos hs (by omega)) hpe)
          (mul_pos (euler_wallis_identity ha hb (2 * m + 2)).1
            (euler_wallis_identity ha hb (2 * m)).1)
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]; linarith
    · have h := halt (2 * m)
      rw [show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul] at h; linarith
    · have h := halt (2 * m + 1)
      rw [pow_succ, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num] at h; linarith
    · have hd := hdiff2 (2 * m + 1)
      rw [pow_succ, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num] at hd
      have hpos2 : 0 < shiftCoeffA s (2 * m + 3) *
          (∏ k ∈ Finset.range (2 * m + 2), shiftCoeffB s (k + 1)) /
          (convDen (shiftCoeffA s) (shiftCoeffB s) (2 * m + 3) *
            convDen (shiftCoeffA s) (shiftCoeffB s) (2 * m + 1)) :=
        div_pos (mul_pos (shiftCoeffA_pos hs (by omega)) hpo)
          (mul_pos (euler_wallis_identity ha hb (2 * m + 3)).1
            (euler_wallis_identity ha hb (2 * m + 1)).1)
      have : evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m + 3) -
          evalCF (shiftCoeffA s) (shiftCoeffB s) (2 * m + 1) = -
          (shiftCoeffA s (2 * m + 3) *
            (∏ k ∈ Finset.range (2 * m + 2), shiftCoeffB s (k + 1)) /
            (convDen (shiftCoeffA s) (shiftCoeffB s) (2 * m + 3) *
              convDen (shiftCoeffA s) (shiftCoeffB s) (2 * m + 1))) := by
        rw [hd]; ring
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]; linarith
  -- Mobius shift functional equation: V(s) = a_s(0) + b_s(1) / V(s + 1)
  have hmob : continuumValue s = shiftCoeffA s 0 + shiftCoeffB s 1 / continuumValue (s + 1) := by
    have hv1 := hsingle (s + 1) (by linarith)
    rw [show s + 1 - 2 = s - 1 by ring, show s + 1 - 1 = s by ring] at hv1
    have hmk_s := ne_of_gt (hpos s (by linarith))
    have hmk_sm1 := ne_of_gt (hpos (s - 1) (by linarith))
    have hs1 : s + 1 ≠ 0 := by linarith
    have h2s1 : 2 * (s + 1) - 1 ≠ 0 := by linarith
    rw [hv1]
    simp only [continuumValue, shiftCoeffA, shiftCoeffB, Nat.cast_zero, Nat.cast_one, zero_add]
    field_simp [hmk_s, hmk_sm1, hs1, h2s1]
    ring
  exact ⟨hVpos, htend, halt, hbrack, hmob⟩

/-! ## Section 5: Base integrals and proofs of Conjecture A and Henri Cohen's Conjecture A_{1/2} -/

private theorem padeIntegral_zero_and_one :
    padeIntegral 0 = 22 - 7 * Real.pi ∧
      padeIntegral 1 = (219 * Real.pi - 688) / 4 ∧
      masterKernel (-1) = 2 * (Real.pi - 3) ∧
      masterKernel 0 = (22 - 7 * Real.pi) / 2 := by
  -- Change variable u = t^2 on [0, 1] for x = 0 and x = 1
  have hsub_sq : ∀ n : ℕ, padeIntegral (n : ℝ) =
      ∫ t in (0 : ℝ)..1,
        2 * t ^ (2 * n + 2) * (1 - t ^ 2) ^ (n + 1) * (2 - 5 * t ^ 2) /
          (1 + t ^ 2) ^ (2 * n + 1) := by
    intro n
    let g : ℝ → ℝ := fun u =>
      u ^ ((n : ℝ) + 1 / 2) * (1 - u) ^ ((n : ℝ) + 1) * (2 - 5 * u) /
        (1 + u) ^ (2 * (n : ℝ) + 1)
    have hcv := intervalIntegral.integral_comp_mul_deriv'
      (f := fun t : ℝ => t ^ 2) (f' := fun t : ℝ => 2 * t) (g := g) (a := 0) (b := 1)
      (fun t _ => by
        exact ((hasDerivAt_id' t).pow 2).congr_deriv (by ring))
      (by fun_prop)
      (by
        refine ContinuousOn.div (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (by fun_prop)) ?_ ?_
        · exact continuousOn_id.rpow_const (fun _ _ => Or.inr (by
            linarith [Nat.cast_nonneg (α := ℝ) n]))
        · exact (continuousOn_const.sub continuousOn_id).rpow_const
            (fun _ _ => Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        · exact (continuousOn_const.add continuousOn_id).rpow_const
            (fun u hu => Or.inl (ne_of_gt (show (0 : ℝ) < 1 + u by
              rcases Set.mem_image _ _ _ |>.mp hu with ⟨t, _, rfl⟩; linarith [sq_nonneg t])))
        · intro u hu
          rcases Set.mem_image _ _ _ |>.mp hu with ⟨t, _, rfl⟩
          exact ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
    simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow] at hcv
    change (∫ u in (0 : ℝ)..1, g u) = _
    rw [← hcv]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [g, Function.comp_apply]
    have ht2 : (t ^ 2) ^ ((n : ℝ) + 1 / 2) = t ^ (2 * n + 1) := by
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · rw [zero_pow (by norm_num), Real.zero_rpow (by positivity), zero_pow (by omega)]
      · rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (le_of_lt htp),
          ← Real.rpow_natCast t (2 * n + 1)]
        congr 1; push_cast; ring
    have hm : (1 - t ^ 2) ^ ((n : ℝ) + 1) = (1 - t ^ 2) ^ (n + 1) := by
      rw [← Real.rpow_natCast (1 - t ^ 2) (n + 1)]; congr 1; push_cast; ring
    have hp : (1 + t ^ 2) ^ (2 * (n : ℝ) + 1) = (1 + t ^ 2) ^ (2 * n + 1) := by
      rw [← Real.rpow_natCast (1 + t ^ 2) (2 * n + 1)]; congr 1; push_cast; ring
    rw [ht2, hm, hp]
    rw [show t ^ (2 * n + 2) = t ^ (2 * n + 1) * t by rw [← pow_succ]]
    ring
  have hj0 : padeIntegral 0 = 22 - 7 * Real.pi := by
    have hs := hsub_sq 0
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_one] at hs
    rw [hs]
    let A0 : ℝ → ℝ := fun t => 2 * t ^ 5 - 8 * t ^ 3 + 28 * t - 28 * Real.arctan t
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt A0 (2 * t ^ 2 * (1 - t ^ 2) * (2 - 5 * t ^ 2) / (1 + t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt A0
          (2 * (5 * t ^ (5 - 1) * 1) - 8 * (3 * t ^ (3 - 1) * 1) + 28 * 1 -
            28 * (1 / (1 + t ^ 2))) t :=
        ((((hasDerivAt_id' t).pow 5).const_mul 2).sub
          (((hasDerivAt_id' t).pow 3).const_mul 8)).add ((hasDerivAt_id' t).const_mul 28) |>.sub
          ((Real.hasDerivAt_arctan t).const_mul 28)
      have hne : 1 + t ^ 2 ≠ 0 := by positivity
      refine h1.congr_deriv ?_
      field_simp [hne]; ring
    have hint : IntervalIntegrable
        (fun t : ℝ => 2 * t ^ 2 * (1 - t ^ 2) * (2 - 5 * t ^ 2) / (1 + t ^ 2))
        MeasureTheory.volume 0 1 :=
      (ContinuousOn.div (by fun_prop) (by fun_prop) (fun t _ => by positivity)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [A0, Real.arctan_one, Real.arctan_zero]
    ring
  have hj1 : padeIntegral 1 = (219 * Real.pi - 688) / 4 := by
    have hs := hsub_sq 1
    simp only [Nat.cast_one] at hs
    rw [hs]
    let A1 : ℝ → ℝ := fun t =>
      14 * t / (1 + t ^ 2) ^ 2 - 83 * t / (1 + t ^ 2) - 150 * t + 18 * t ^ 3 - 2 * t ^ 5 +
        219 * Real.arctan t
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt A1
        (2 * t ^ 4 * (1 - t ^ 2) ^ 2 * (2 - 5 * t ^ 2) / (1 + t ^ 2) ^ 3) t := by
      intro t _
      have hw : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_id' t).pow 2).const_add (1 : ℝ)
      have hw2 : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t :=
        (hw.pow 2).congr_deriv (by ring)
      have hne : 1 + t ^ 2 ≠ 0 := by positivity
      have hd1 := ((hasDerivAt_id' t).const_mul 14).div hw2 (pow_ne_zero 2 hne)
      have hd2 := ((hasDerivAt_id' t).const_mul 83).div hw hne
      have hd3 := ((((hasDerivAt_id' t).const_mul (-150)).add
        ((hasDerivAt_pow 3 t).const_mul 18)).sub
        ((hasDerivAt_pow 5 t).const_mul 2)).add
        ((Real.hasDerivAt_arctan t).const_mul 219)
      have hall : HasDerivAt A1 _ t := ((hd1.sub hd2).add hd3).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          dsimp only [A1]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]; ring)
      refine hall.congr_deriv ?_
      field_simp [hne]; ring
    have hint : IntervalIntegrable
        (fun t : ℝ => 2 * t ^ 4 * (1 - t ^ 2) ^ 2 * (2 - 5 * t ^ 2) / (1 + t ^ 2) ^ 3)
        MeasureTheory.volume 0 1 :=
      (ContinuousOn.div (by fun_prop) (by fun_prop) (fun t _ => by positivity)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [A1, Real.arctan_one, Real.arctan_zero]
    ring
  obtain ⟨hfact, _, _, _, _, hrec⟩ := master_kernel_factorization_and_recurrence
  have hk0 : masterKernel 0 = (22 - 7 * Real.pi) / 2 := by
    have h := hfact 0 (by norm_num); rw [hj0] at h; linarith
  have hk1 : masterKernel 1 = (219 * Real.pi - 688) / 48 := by
    have h := hfact 1 (by norm_num); rw [hj1] at h; linarith
  have hkm1 : masterKernel (-1) = 2 * (Real.pi - 3) := by
    have h := hrec 1 (by norm_num)
    norm_num at h
    rw [hk1, hk0] at h; linarith
  exact ⟨hj0, hj1, hkm1, hk0⟩

private theorem padeIntegral_half_and_three_halves :
    padeIntegral (1 / 2) = 69 * √2 * Real.log (1 + √2) - 86 ∧
      padeIntegral (3 / 2) = (8479 - 13605 / 2 * √2 * Real.log (1 + √2)) / 24 ∧
      masterKernel (-1 / 2) = 2 * cohenDenom ∧
      masterKernel (1 / 2) = (1 - 69 * cohenDenom) / 24 := by
  have hsub_v : ∀ n : ℕ, padeIntegral ((n : ℝ) + 1 / 2) =
      ∫ v in (0 : ℝ)..1,
        2 * v ^ (2 * n + 4) * (1 - v ^ 2) ^ (n + 1) * (5 * v ^ 2 - 3) /
          (2 - v ^ 2) ^ (2 * n + 2) := by
    intro n
    let g : ℝ → ℝ := fun u =>
      u ^ (((n : ℝ) + 1 / 2) + 1 / 2) * (1 - u) ^ (((n : ℝ) + 1 / 2) + 1) * (2 - 5 * u) /
        (1 + u) ^ (2 * ((n : ℝ) + 1 / 2) + 1)
    have hcv := intervalIntegral.integral_comp_mul_deriv'
      (f := fun v : ℝ => 1 - v ^ 2) (f' := fun v : ℝ => -2 * v) (g := g) (a := 0) (b := 1)
      (fun v _ => by
        simpa using ((hasDerivAt_id' v).pow 2).const_sub (1 : ℝ))
      (by fun_prop)
      (by
        refine ContinuousOn.div (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (by fun_prop)) ?_ ?_
        · exact continuousOn_id.rpow_const (fun _ _ => Or.inr (by
            linarith [Nat.cast_nonneg (α := ℝ) n]))
        · exact (continuousOn_const.sub continuousOn_id).rpow_const
            (fun _ _ => Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        · exact (continuousOn_const.add continuousOn_id).rpow_const
            (fun u hu => Or.inl (ne_of_gt (show (0 : ℝ) < 1 + u by
              rcases Set.mem_image _ _ _ |>.mp hu with ⟨v, hv, rfl⟩
              rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hv; nlinarith [hv.1, hv.2])))
        · intro u hu
          rcases Set.mem_image _ _ _ |>.mp hu with ⟨v, hv, rfl⟩
          rw [Set.uIcc_of_le zero_le_one] at hv
          exact ne_of_gt (Real.rpow_pos_of_pos (by nlinarith [hv.1, hv.2]) _))
    have h0 : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
    have h1 : (1 : ℝ) - 1 ^ 2 = 0 := by norm_num
    rw [h0, h1] at hcv
    change (∫ u in (0 : ℝ)..1, g u) = _
    rw [intervalIntegral.integral_symm 1 0, ← hcv, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hv
    simp only [g, Function.comp_apply]
    have hu : (1 - v ^ 2) ^ ((n : ℝ) + 1 / 2 + 1 / 2) = (1 - v ^ 2) ^ (n + 1) := by
      rw [← Real.rpow_natCast (1 - v ^ 2) (n + 1)]; congr 1; push_cast; ring
    have hm : (1 - (1 - v ^ 2)) ^ ((n : ℝ) + 1 / 2 + 1) = v ^ (2 * n + 3) := by
      rw [show 1 - (1 - v ^ 2) = v ^ 2 by ring]
      rcases eq_or_lt_of_le hv.1 with rfl | hvp
      · rw [zero_pow (by norm_num), Real.zero_rpow (by positivity), zero_pow (by omega)]
      · rw [← Real.rpow_natCast v 2, ← Real.rpow_mul (le_of_lt hvp),
          ← Real.rpow_natCast v (2 * n + 3)]
        congr 1; push_cast; ring
    have hp : (1 + (1 - v ^ 2)) ^ (2 * ((n : ℝ) + 1 / 2) + 1) = (2 - v ^ 2) ^ (2 * n + 2) := by
      rw [show 1 + (1 - v ^ 2) = 2 - v ^ 2 by ring,
        ← Real.rpow_natCast (2 - v ^ 2) (2 * n + 2)]
      congr 1; push_cast; ring
    rw [hu, hm, hp, show v ^ (2 * n + 4) = v ^ (2 * n + 3) * v by rw [← pow_succ]]
    ring
  have hs2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let Lf : ℝ → ℝ := fun v => Real.log ((√2 + v) / (√2 - v))
  have hLf_deriv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Lf (2 * √2 / (2 - v ^ 2)) v := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hp : 0 < √2 + v := by linarith [hv.1]
    have hm : 0 < √2 - v := by linarith [hv.2]
    have hq : HasDerivAt (fun x : ℝ => (√2 + x) / (√2 - x))
        ((1 * (√2 - v) - (√2 + v) * (-1)) / (√2 - v) ^ 2) v := by
      have d1 : HasDerivAt (fun x : ℝ => √2 + x) 1 v := (hasDerivAt_id' v).const_add √2
      have d2 : HasDerivAt (fun x : ℝ => √2 - x) (-1) v := (hasDerivAt_id' v).const_sub √2
      exact d1.div d2 (ne_of_gt hm)
    refine (hq.log (ne_of_gt (div_pos hp hm))).congr_deriv ?_
    have hw : 2 - v ^ 2 = (√2 + v) * (√2 - v) := by linear_combination -hs2_sq
    rw [hw]
    field_simp [ne_of_gt hp, ne_of_gt hm]; ring
  have hLf0 : Lf 0 = 0 := by simp [Lf]
  have hLf1 : Lf 1 = 2 * Real.log (1 + √2) := by
    simp only [Lf]
    have hrat : (√2 + 1) / (√2 - 1) = (1 + √2) ^ 2 := by
      have hm : √2 - 1 ≠ 0 := by linarith
      rw [div_eq_iff hm]; nlinarith [hs2_sq]
    rw [hrat, Real.log_pow]; norm_num
  have hj12 : padeIntegral (1 / 2) = 69 * √2 * Real.log (1 + √2) - 86 := by
    have hs := hsub_v 0
    simp only [Nat.cast_zero, zero_add, mul_zero, pow_one] at hs
    rw [hs]
    let B0 : ℝ → ℝ := fun v =>
      -14 * v / (2 - v ^ 2) - 62 * v - 8 * v ^ 3 - 2 * v ^ 5 + (69 / √2) * Lf v
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt B0 (2 * v ^ 4 * (1 - v ^ 2) * (5 * v ^ 2 - 3) / (2 - v ^ 2) ^ 2) v := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hw_pos : 0 < 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
      have hw : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-2 * v) v :=
        (((hasDerivAt_id' v).pow 2).const_sub (2 : ℝ)).congr_deriv (by ring)
      have d1 := ((hasDerivAt_id' v).const_mul (-14)).div hw (ne_of_gt hw_pos)
      have d2 := ((((hasDerivAt_id' v).const_mul (-62)).sub
        ((hasDerivAt_pow 3 v).const_mul 8)).sub
        ((hasDerivAt_pow 5 v).const_mul 2)).add
        ((hLf_deriv v (by rwa [Set.uIcc_of_le zero_le_one])).const_mul (69 / √2))
      have hall : HasDerivAt B0 _ v := (d1.add d2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          dsimp only [B0]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]; ring)
      refine hall.congr_deriv ?_
      have hwne : 2 - v ^ 2 ≠ 0 := ne_of_gt hw_pos
      have hsne : (√2 : ℝ) ≠ 0 := ne_of_gt hs2_pos
      field_simp [hwne, hsne]; ring
    have hint : IntervalIntegrable
        (fun v : ℝ => 2 * v ^ 4 * (1 - v ^ 2) * (5 * v ^ 2 - 3) / (2 - v ^ 2) ^ 2)
        MeasureTheory.volume 0 1 := by
      refine (ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one] at hv
      exact pow_ne_zero 2 (ne_of_gt (by nlinarith [hv.1, hv.2]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [B0, hLf1, hLf0]
    have hsne : (√2 : ℝ) ≠ 0 := ne_of_gt hs2_pos
    rw [eq_comm]; field_simp [hsne]; norm_num
    linear_combination 69 * Real.log (1 + √2) * hs2_sq
  have hj32 : padeIntegral (3 / 2) = (8479 - 13605 / 2 * √2 * Real.log (1 + √2)) / 24 := by
    have hs := hsub_v 1
    rw [show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hs
    rw [hs]
    let B1 : ℝ → ℝ := fun v =>
      (28 / 3 : ℝ) * v / (2 - v ^ 2) ^ 3 - (319 / 6 : ℝ) * v / (2 - v ^ 2) ^ 2 +
        (1305 / 8 : ℝ) * v / (2 - v ^ 2) + 214 * v + 18 * v ^ 3 + 2 * v ^ 5 -
        (4535 / (16 * √2)) * Lf v
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt B1 (2 * v ^ 6 * (1 - v ^ 2) ^ 2 * (5 * v ^ 2 - 3) / (2 - v ^ 2) ^ 4) v := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hw_pos : 0 < 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
      have hw : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-2 * v) v :=
        (((hasDerivAt_id' v).pow 2).const_sub (2 : ℝ)).congr_deriv (by ring)
      have d1 := ((hasDerivAt_id' v).const_mul (28 / 3 : ℝ)).div (hw.pow 3)
        (pow_ne_zero 3 (ne_of_gt hw_pos))
      have d2 := ((hasDerivAt_id' v).const_mul (319 / 6 : ℝ)).div (hw.pow 2)
        (pow_ne_zero 2 (ne_of_gt hw_pos))
      have d3 := ((hasDerivAt_id' v).const_mul (1305 / 8 : ℝ)).div hw (ne_of_gt hw_pos)
      have d4 := ((((hasDerivAt_id' v).const_mul 214).add
        ((hasDerivAt_pow 3 v).const_mul 18)).add
        ((hasDerivAt_pow 5 v).const_mul 2)).sub
        ((hLf_deriv v (by rwa [Set.uIcc_of_le zero_le_one])).const_mul (4535 / (16 * √2)))
      have hall : HasDerivAt B1 _ v := (((d1.sub d2).add d3).add d4).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          dsimp only [B1]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]; ring)
      refine hall.congr_deriv ?_
      have hwne : 2 - v ^ 2 ≠ 0 := ne_of_gt hw_pos
      have hsne : (√2 : ℝ) ≠ 0 := ne_of_gt hs2_pos
      simp only [Pi.pow_apply]; field_simp [hwne, hsne]; ring
    have hint : IntervalIntegrable
        (fun v : ℝ => 2 * v ^ 6 * (1 - v ^ 2) ^ 2 * (5 * v ^ 2 - 3) / (2 - v ^ 2) ^ 4)
        MeasureTheory.volume 0 1 := by
      refine (ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one] at hv
      exact pow_ne_zero 4 (ne_of_gt (by nlinarith [hv.1, hv.2]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [B1, hLf1, hLf0]
    have hsne : (√2 : ℝ) ≠ 0 := ne_of_gt hs2_pos
    have hlog : 4535 / (16 * √2) * (2 * Real.log (1 + √2)) =
        (4535 / 16 : ℝ) * √2 * Real.log (1 + √2) := by
      have h1 : (1 : ℝ) / √2 = √2 / 2 := by
        rw [div_eq_div_iff hsne two_ne_zero]; linarith [hs2_sq]
      calc 4535 / (16 * √2) * (2 * Real.log (1 + √2))
          = (4535 / 8 : ℝ) * ((1 : ℝ) / √2) * Real.log (1 + √2) := by ring
        _ = (4535 / 8 : ℝ) * (√2 / 2) * Real.log (1 + √2) := by rw [h1]
        _ = (4535 / 16 : ℝ) * √2 * Real.log (1 + √2) := by ring
    rw [hlog]; ring
  obtain ⟨hfact, _, _, _, _, hrec⟩ := master_kernel_factorization_and_recurrence
  have hk12 : masterKernel (1 / 2) = (1 - 69 * cohenDenom) / 24 := by
    have h := hfact (1 / 2) (by norm_num)
    rw [hj12] at h; simp only [cohenDenom]; linarith
  have hk32 : masterKernel (3 / 2) = (8479 - 13605 / 2 * √2 * Real.log (1 + √2)) / 480 := by
    have h := hfact (3 / 2) (by norm_num); rw [hj32] at h; linarith
  have hkm12 : masterKernel (-1 / 2) = 2 * cohenDenom := by
    have h := hrec (3 / 2) (by norm_num)
    norm_num at h
    rw [hk32, hk12] at h; simp only [cohenDenom] at h ⊢; linarith
  exact ⟨hj12, hj32, hkm12, hk12⟩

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
  obtain ⟨hj0, _, hkm1, _⟩ := padeIntegral_zero_and_one
  obtain ⟨hj12, _, hkm12, _⟩ := padeIntegral_half_and_three_halves
  have hpos := master_kernel_factorization_and_recurrence.2.1
  have hjsign := master_kernel_factorization_and_recurrence.2.2.2.2.1.2.2.2.2
  have hp1 : Real.pi - 3 = (1 / 2 : ℝ) * masterKernel (-1) := by linarith
  have hc1 : cohenDenom = (1 / 2 : ℝ) * masterKernel (-1 / 2) := by linarith
  have hc2 : 1 - 69 * cohenDenom = 4 * padeIntegral (1 / 2) := by
    rw [hj12]; simp only [cohenDenom]; ring
  exact ⟨hp1, by linarith [hpos (-1) (by norm_num)], hj0.symm,
    by linarith [hjsign 0 (by norm_num)], hc1, by linarith [hpos (-1 / 2) (by norm_num)],
    hc2, by linarith [hjsign (1 / 2) (by norm_num)]⟩

private theorem continuumValue_zero : continuumValue 0 = 1 / (Real.pi - 3) := by
  obtain ⟨_, _, hkm1, hk0⟩ := padeIntegral_zero_and_one
  have hpi : Real.pi - 3 ≠ 0 := ne_of_gt positive_integral_identities.2.1
  unfold continuumValue
  rw [show (0 : ℝ) - 1 = -1 by norm_num, hkm1, hk0]
  field_simp [hpi]; ring

private theorem continuumValue_half : continuumValue (1 / 2) = 1 / (4 * cohenDenom) := by
  obtain ⟨_, _, hkm12, hk12⟩ := padeIntegral_half_and_three_halves
  have hc : cohenDenom ≠ 0 := ne_of_gt positive_integral_identities.2.2.2.2.2.1
  unfold continuumValue
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, hkm12, hk12]
  field_simp [hc]; ring

private theorem prod_zero_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + 0) + 1) * (2 * ((k : ℝ) + 0) + 2) =
      ((2 * n + 2).factorial : ℝ) := by
  induction n with
  | zero => simp [Nat.factorial]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    rw [show 2 * (m + 1) + 2 = (2 * m + 2 + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 2 + 1), Nat.factorial_succ (2 * m + 2)]
    push_cast; ring

private theorem prod_half_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + 1 / 2) + 1) * (2 * ((k : ℝ) + 1 / 2) + 2) =
      ((2 * n + 3).factorial : ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    rw [show 2 * (m + 1) + 3 = (2 * m + 3 + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 3 + 1), Nat.factorial_succ (2 * m + 3)]
    push_cast; ring

private theorem convNum_pos {a b : ℕ → ℝ}
    (ha0 : 0 < a 0) (ha : ∀ i, 1 ≤ i → 0 < a i) (hb : ∀ i, 1 ≤ i → 0 ≤ b i) :
    ∀ n : ℕ, 0 < convNumAux a b (n + 1)
  | 0 => ha0
  | 1 => add_pos_of_pos_of_nonneg (mul_pos (ha 1 le_rfl) ha0)
      (mul_nonneg (hb 1 le_rfl) zero_le_one)
  | n + 2 => add_pos_of_pos_of_nonneg
      (mul_pos (ha (n + 2) (by omega)) (convNum_pos ha0 ha hb (n + 1)))
      (mul_nonneg (hb (n + 2) (by omega)) (le_of_lt (convNum_pos ha0 ha hb n)))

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
  obtain ⟨ha_eq, hb_eq⟩ := shift_eq_zero_coeffs
  obtain ⟨_, htend, _, hbrack, _⟩ := shifted_continuum_cf.1 0 (by norm_num)
  rw [ha_eq, hb_eq, continuumValue_zero] at htend hbrack
  have ha : ∀ i, 1 ≤ i → 0 < coeffA i := by
    rw [← ha_eq]; exact fun _ hi => shiftCoeffA_pos (by norm_num) hi
  have hb : ∀ i, 1 ≤ i → 0 ≤ coeffB i := by
    rw [← hb_eq]; exact fun _ hi => le_of_lt (shiftCoeffB_pos (by norm_num) hi)
  have hp_pos : ∀ n, 0 < convNum coeffA coeffB n :=
    convNum_pos (by simp [coeffA]) ha hb
  have hq_pos : ∀ n, 0 < convDen coeffA coeffB n := fun n => (euler_wallis_identity ha hb n).1
  have hpi3 : 0 < Real.pi - 3 := positive_integral_identities.2.1
  -- Dual convergence 3 + Q_n / P_n -> pi
  have hdual : Filter.Tendsto (fun n : ℕ => 3 + convDen coeffA coeffB n / convNum coeffA coeffB n)
      Filter.atTop (nhds Real.pi) := by
    have hinv := htend.inv₀ (ne_of_gt (one_div_pos.mpr hpi3))
    rw [one_div, inv_inv] at hinv
    have hadd := hinv.const_add 3
    rw [show 3 + (Real.pi - 3) = Real.pi by ring] at hadd
    refine hadd.congr (fun n => ?_)
    rw [(euler_wallis_identity ha hb n).2.1, inv_div]
  -- Exact Pade remainder
  have hrem : ∀ n : ℕ,
      convDen coeffA coeffB n - (Real.pi - 3) * convNum coeffA coeffB n =
        (-2 : ℝ) ^ n * ((2 * n).factorial : ℝ) * padeIntegral (n : ℝ) ∧
      convDen coeffA coeffB n - (Real.pi - 3) * convNum coeffA coeffB n =
        (-2 : ℝ) ^ n * ((2 * n + 2).factorial : ℝ) * masterKernel (n : ℝ) := by
    intro n
    have hr := shiftMinimalSol_eq_remainder (s := 0) (by norm_num) (n + 1)
    rw [ha_eq, hb_eq, continuumValue_zero,
      show (0 : ℝ) - 1 = -1 by norm_num, padeIntegral_zero_and_one.2.2.1] at hr
    have hlhs : (1 / 2 : ℝ) * (2 * (Real.pi - 3)) *
        (1 / (Real.pi - 3) * convDenAux coeffA coeffB (n + 1) -
          convNumAux coeffA coeffB (n + 1)) =
        convDen coeffA coeffB n - (Real.pi - 3) * convNum coeffA coeffB n := by
      simp only [convDen, convNum]; field_simp [ne_of_gt hpi3]
    have hrhs : shiftMinimalSol 0 (n + 1) =
        (-2 : ℝ) ^ n * ((2 * n + 2).factorial : ℝ) * masterKernel (n : ℝ) := by
      change (-2 : ℝ) ^ n *
        (∏ k ∈ Finset.range (n + 1), (2 * ((k : ℝ) + 0) + 1) * (2 * ((k : ℝ) + 0) + 2)) *
        masterKernel ((n : ℝ) + 0) = _
      rw [prod_zero_eq_factorial, add_zero]
    have hmk_eq : convDen coeffA coeffB n - (Real.pi - 3) * convNum coeffA coeffB n =
        (-2 : ℝ) ^ n * ((2 * n + 2).factorial : ℝ) * masterKernel (n : ℝ) := by
      rw [← hlhs, ← hr, hrhs]
    refine ⟨?_, hmk_eq⟩
    rw [hmk_eq, master_kernel_factorization_and_recurrence.1 (n : ℝ)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      show 2 * n + 2 = (2 * n) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  -- Bracketing for both 1/(pi-3) and pi
  have hbr : ∀ m : ℕ,
      evalCF coeffA coeffB (2 * m) < 1 / (Real.pi - 3) ∧
      1 / (Real.pi - 3) < evalCF coeffA coeffB (2 * m + 1) ∧
      3 + convDen coeffA coeffB (2 * m + 1) / convNum coeffA coeffB (2 * m + 1) < Real.pi ∧
      Real.pi < 3 + convDen coeffA coeffB (2 * m) / convNum coeffA coeffB (2 * m) := by
    intro m
    obtain ⟨_, hlt, hgt, _⟩ := hbrack m
    refine ⟨hlt, hgt, ?_, ?_⟩
    · rw [(euler_wallis_identity ha hb (2 * m + 1)).2.1] at hgt
      have := (div_lt_div_iff₀ hpi3 (hq_pos (2 * m + 1))).mp hgt
      have h2 : convDen coeffA coeffB (2 * m + 1) / convNum coeffA coeffB (2 * m + 1) <
          Real.pi - 3 := (div_lt_iff₀ (hp_pos (2 * m + 1))).mpr (by linarith)
      linarith
    · rw [(euler_wallis_identity ha hb (2 * m)).2.1] at hlt
      have := (div_lt_div_iff₀ (hq_pos (2 * m)) hpi3).mp hlt
      have h2 : Real.pi - 3 < convDen coeffA coeffB (2 * m) / convNum coeffA coeffB (2 * m) :=
        (lt_div_iff₀ (hp_pos (2 * m))).mpr (by linarith)
      linarith
  -- Product of b_k for s = 0
  have hprod0 : ∀ n : ℕ, ∏ k ∈ Finset.range (n + 1), coeffB (k + 1) =
      ((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1) := by
    intro n
    rw [← hb_eq, shift_prod_b_eq 0 (n + 1), prod_zero_eq_factorial n,
      zpow_neg, zpow_natCast, show 2 * (n + 1) = 2 * n + 2 by omega]
    ring
  -- Euler-Wallis telescoping series (with absolute convergence via alternating ratio < 1)
  have hterm1 : ∀ n : ℕ,
      (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
        (convDen coeffA coeffB n * convDen coeffA coeffB (n + 1)) =
      evalCF coeffA coeffB (n + 1) - evalCF coeffA coeffB n := by
    intro n
    obtain ⟨hq0, he0, _⟩ := euler_wallis_identity ha hb n
    obtain ⟨hq1, he1, hw1⟩ := euler_wallis_identity ha hb (n + 1)
    rw [he1, he0, div_sub_div _ _ (ne_of_gt hq1) (ne_of_gt hq0)]
    have hw1' : convNum coeffA coeffB (n + 1) * convDen coeffA coeffB n -
        convDen coeffA coeffB (n + 1) * convNum coeffA coeffB n =
        (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) := by
      rw [hprod0 n, show (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n by
        rw [pow_succ, pow_succ]; ring] at hw1
      simp only [convNum, convDen]; linarith
    rw [hw1', mul_comm (convDen coeffA coeffB n)]
  have hterm2 : ∀ n : ℕ,
      (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
        (convNum coeffA coeffB n * convNum coeffA coeffB (n + 1)) =
      convDen coeffA coeffB n / convNum coeffA coeffB n -
        convDen coeffA coeffB (n + 1) / convNum coeffA coeffB (n + 1) := by
    intro n
    obtain ⟨_, _, hw1⟩ := euler_wallis_identity ha hb (n + 1)
    have hp0 := hp_pos n; have hp1 := hp_pos (n + 1)
    rw [div_sub_div _ _ (ne_of_gt hp0) (ne_of_gt hp1)]
    simp only [convNum, convDen] at hw1 hp0 hp1 ⊢
    have hsub : convDenAux coeffA coeffB (n + 1) * convNumAux coeffA coeffB (n + 2) -
        convNumAux coeffA coeffB (n + 1) * convDenAux coeffA coeffB (n + 2) =
        convNumAux coeffA coeffB (n + 2) * convDenAux coeffA coeffB (n + 1) -
          convNumAux coeffA coeffB (n + 1) * convDenAux coeffA coeffB (n + 2) := by ring
    rw [hsub, hw1, hprod0 n, show (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n by
      rw [pow_succ, pow_succ]; ring]
  have hrat_decay : ∀ (X : ℕ → ℝ),
      (∀ n, 0 < X n) →
      (∀ n, coeffA (n + 1) * X n + coeffB (n + 1) * (if n = 0 then 0 else X (n - 1)) ≤ X (n + 1)) →
      Summable (fun n : ℕ =>
        (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) / (X n * X (n + 1))) := by
    intro X hXp hXrec
    let t : ℕ → ℝ := fun n =>
      (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) / (X n * X (n + 1))
    have ht_pos : ∀ n, 0 < t n := fun n => by
      have := hXp n; have := hXp (n + 1); positivity
    have ht_step : ∀ n : ℕ, t (n + 1) ≤ (1 / 2 : ℝ) * t n := by
      intro n
      have hrec1 := hXrec (n + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec1
      have hX2 : coeffB (n + 2) * X n < X (n + 2) := by
        have := mul_pos (ha (n + 2) (by omega)) (hXp (n + 1)); linarith
      have hX2' : 2 * coeffB (n + 2) * X n ≤ X (n + 2) := by
        have hrec0 := hXrec n
        have hnn : 0 ≤ coeffB (n + 1) * (if n = 0 then 0 else X (n - 1)) := by
          split_ifs
          · simp
          · exact mul_nonneg (hb (n + 1) (by omega)) (le_of_lt (hXp _))
        have hX1 : coeffA (n + 1) * X n ≤ X (n + 1) := by linarith
        have hab : coeffB (n + 2) ≤ coeffA (n + 2) * coeffA (n + 1) := by
          simp only [coeffA, coeffB, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          have hm : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hdiff : (7 * ((n : ℝ) + 2) ^ 2 + 17 * ((n : ℝ) + 2) + 7) *
                (7 * ((n : ℝ) + 1) ^ 2 + 17 * ((n : ℝ) + 1) + 7) -
              2 * ((n : ℝ) + 2) ^ 2 * (2 * ((n : ℝ) + 2) - 1) ^ 2 =
              41 * (n : ℝ) ^ 4 + 476 * (n : ℝ) ^ 3 + 1949 * (n : ℝ) ^ 2 +
                3366 * (n : ℝ) + 2067 := by
            ring
          nlinarith [pow_nonneg hm 3, pow_nonneg hm 4]
        have hmul : coeffB (n + 2) * X n ≤ coeffA (n + 2) * X (n + 1) :=
          calc coeffB (n + 2) * X n
              ≤ coeffA (n + 2) * coeffA (n + 1) * X n :=
                mul_le_mul_of_nonneg_right hab (le_of_lt (hXp n))
            _ = coeffA (n + 2) * (coeffA (n + 1) * X n) := by ring
            _ ≤ coeffA (n + 2) * X (n + 1) :=
                mul_le_mul_of_nonneg_left hX1 (le_of_lt (ha (n + 2) (by omega)))
        linarith
      have hfac : ((2 * (n + 2)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 2) =
          coeffB (n + 2) * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) := by
        rw [← hprod0 (n + 1), ← hprod0 n, Finset.prod_range_succ]; ring
      simp only [t]
      rw [hfac]
      have hXn := hXp n; have hXn1 := hXp (n + 1); have hXn2 := hXp (n + 2)
      have hb2 : 0 < coeffB (n + 2) := by
        rw [← hb_eq]; exact shiftCoeffB_pos (by norm_num) (by omega)
      let F : ℝ := ((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)
      have hFp : 0 < F := by positivity
      calc coeffB (n + 2) * F / (X (n + 1) * X (n + 2))
          ≤ coeffB (n + 2) * F / (X (n + 1) * (2 * coeffB (n + 2) * X n)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hX2' (le_of_lt hXn1))
        _ = (1 / 2 : ℝ) * (F / (X n * X (n + 1))) := by
            field_simp [ne_of_gt hXn, ne_of_gt hXn1, ne_of_gt hb2]
    have hle : ∀ n : ℕ, t n ≤ t 0 * (1 / 2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [pow_succ]; linarith [ht_step m]
    exact Summable.of_nonneg_of_le (fun n => le_of_lt (ht_pos n)) hle
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (t 0))
  have hsum1_abs : Summable (fun n : ℕ =>
      ‖(-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
        (convDen coeffA coeffB n * convDen coeffA coeffB (n + 1))‖) := by
    have hs := hrat_decay (convDen coeffA coeffB) hq_pos (fun n => by
      cases n with
      | zero => simp [convDen, convDenAux]
      | succ m => simp [convDen, convDenAux])
    refine hs.congr (fun n => ?_)
    have h1 := hq_pos n; have h2 := hq_pos (n + 1)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_pos (mul_pos h1 h2)]
  have hsum2_abs : Summable (fun n : ℕ =>
      ‖(-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
        (convNum coeffA coeffB n * convNum coeffA coeffB (n + 1))‖) := by
    have hs := hrat_decay (convNum coeffA coeffB) hp_pos (fun n => by
      cases n with
      | zero =>
        simp only [↓reduceIte, mul_zero, add_zero, convNum, convNumAux]
        linarith [hb 1 le_rfl]
      | succ m => simp [convNum, convNumAux])
    refine hs.congr (fun n => ?_)
    have h1 := hp_pos n; have h2 := hp_pos (n + 1)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_pos (mul_pos h1 h2)]
  have hser1 : HasSum (fun n : ℕ =>
        (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
          (convDen coeffA coeffB n * convDen coeffA coeffB (n + 1)))
      (1 / (Real.pi - 3) - 7) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum1_abs]
    have htel : ∀ N : ℕ,
        (∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
            (convDen coeffA coeffB n * convDen coeffA coeffB (n + 1))) =
        evalCF coeffA coeffB N - 7 := by
      intro N
      rw [Finset.sum_congr rfl (fun n _ => hterm1 n), Finset.sum_range_sub]
      simp [evalCF, evalCFTail, coeffA]
    simp_rw [htel]
    exact htend.sub_const 7
  have hser2 : HasSum (fun n : ℕ =>
        (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
          (convNum coeffA coeffB n * convNum coeffA coeffB (n + 1)))
      (22 / 7 - Real.pi) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum2_abs]
    have htel : ∀ N : ℕ,
        (∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n * (((2 * (n + 1)).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) /
            (convNum coeffA coeffB n * convNum coeffA coeffB (n + 1))) =
        (1 / 7 : ℝ) - convDen coeffA coeffB N / convNum coeffA coeffB N := by
      intro N
      rw [Finset.sum_congr rfl (fun n _ => hterm2 n), Finset.sum_range_sub']
      simp [convDen, convNum, convDenAux, convNumAux, coeffA]
    simp_rw [htel]
    have hqp : Filter.Tendsto (fun N : ℕ => convDen coeffA coeffB N / convNum coeffA coeffB N)
        Filter.atTop (nhds (Real.pi - 3)) := by
      simpa using hdual.sub_const 3
    have hsub := tendsto_const_nhds (x := (1 / 7 : ℝ)).sub hqp
    rwa [show (1 / 7 : ℝ) - (Real.pi - 3) = 22 / 7 - Real.pi by ring] at hsub
  -- Irrationality of continuumValue k for all k : Nat via Mobius shift from irrational_pi
  have hirr : ∀ k : ℕ, Irrational (continuumValue (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, continuumValue_zero]
      intro ⟨q, hq⟩
      apply irrational_pi
      have hqne : (q : ℝ) ≠ 0 := by
        intro hz; rw [hz] at hq; linarith [one_div_pos.mpr hpi3]
      refine ⟨3 + q⁻¹, ?_⟩
      push_cast
      have : Real.pi - 3 = (q : ℝ)⁻¹ := by
        field_simp [ne_of_gt hpi3, hqne] at hq ⊢; linarith
      linarith
    | succ m ih =>
      intro ⟨q, hq⟩
      apply ih
      have hmob := (shifted_continuum_cf.1 (m : ℝ)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])).2.2.2.2
      rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ← hq] at hmob
      refine ⟨(7 * (m : ℚ) ^ 2 + 17 * (m : ℚ) + 7) +
        (2 * ((m : ℚ) + 1) ^ 2 * (2 * ((m : ℚ) + 1) - 1) ^ 2) / q, ?_⟩
      rw [hmob]; simp only [shiftCoeffA, shiftCoeffB]; push_cast; ring
  exact ⟨htend, hdual, hrem, hbr, hser1, hser2, hirr⟩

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
  have haC : ∀ i, 1 ≤ i → 0 < cohenCoeffA i := fun i _ => by
    simp only [cohenCoeffA]; positivity
  have hbC : ∀ i, 1 ≤ i → 0 ≤ cohenCoeffB i := fun i _ => by
    simp only [cohenCoeffB]; positivity
  have haH : ∀ i, 1 ≤ i → 0 < shiftCoeffA (1 / 2) i := fun _ hi =>
    shiftCoeffA_pos (by norm_num) hi
  have hbH : ∀ i, 1 ≤ i → 0 ≤ shiftCoeffB (1 / 2) i := fun _ hi =>
    le_of_lt (shiftCoeffB_pos (by norm_num) hi)
  have heval_scale : ∀ n : ℕ,
      evalCF cohenCoeffA cohenCoeffB n =
        4 * evalCF (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n := by
    intro n
    rw [(euler_wallis_identity haC hbC n).2.1, (euler_wallis_identity haH hbH n).2.1]
    obtain ⟨hp, hq⟩ := cohen_conv_scaling n
    simp only [convNum, convDen, hp, hq]
    have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hqn : convDenAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1) ≠ 0 :=
      ne_of_gt (convDenAux_pos haH hbH n)
    rw [pow_succ]; field_simp [h4, hqn]
  obtain ⟨_, htendH, _, hbrackH, _⟩ := shifted_continuum_cf.1 (1 / 2) (by norm_num)
  rw [continuumValue_half] at htendH hbrackH
  have hc_pos : 0 < cohenDenom := positive_integral_identities.2.2.2.2.2.1
  have htend : Filter.Tendsto (evalCF cohenCoeffA cohenCoeffB)
      Filter.atTop (nhds (1 / cohenDenom)) := by
    have h4 := htendH.const_mul 4
    rw [show 4 * (1 / (4 * cohenDenom)) = 1 / cohenDenom by
      field_simp [ne_of_gt hc_pos]] at h4
    exact h4.congr (fun n => (heval_scale n).symm)
  -- Dual convergence (5 - Q_n / P_n) / 8 -> log(1 + sqrt 2) / sqrt 2
  have hdual : Filter.Tendsto
      (fun n : ℕ => (5 - convDen cohenCoeffA cohenCoeffB n /
        convNum cohenCoeffA cohenCoeffB n) / 8)
      Filter.atTop (nhds (Real.log (1 + √2) / √2)) := by
    have hinv := htend.inv₀ (ne_of_gt (one_div_pos.mpr hc_pos))
    rw [one_div, inv_inv] at hinv
    have hlin : Filter.Tendsto
        (fun n : ℕ => (5 - (evalCF cohenCoeffA cohenCoeffB n)⁻¹) / 8)
        Filter.atTop (nhds ((5 - cohenDenom) / 8)) :=
      (tendsto_const_nhds.sub hinv).div_const 8
    have htarget : (5 - cohenDenom) / 8 = Real.log (1 + √2) / √2 := by
      have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [cohenDenom]
      have hsne : (√2 : ℝ) ≠ 0 := ne_of_gt hs2
      field_simp [hsne]
      linear_combination 4 * Real.log (1 + √2) * hsq
    rw [htarget] at hlin
    refine hlin.congr (fun n => ?_)
    rw [(euler_wallis_identity haC hbC n).2.1, inv_div]
  -- Exact Pade remainder
  have hrem : ∀ n : ℕ,
      convDen cohenCoeffA cohenCoeffB n - cohenDenom * convNum cohenCoeffA cohenCoeffB n =
        4 * (-8 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) * padeIntegral ((n : ℝ) + 1 / 2) ∧
      convDen cohenCoeffA cohenCoeffB n - cohenDenom * convNum cohenCoeffA cohenCoeffB n =
        4 * (-8 : ℝ) ^ n * ((2 * n + 3).factorial : ℝ) * masterKernel ((n : ℝ) + 1 / 2) := by
    intro n
    have hr := shiftMinimalSol_eq_remainder (s := 1 / 2) (by norm_num) (n + 1)
    have hkm12 : masterKernel ((1 / 2 : ℝ) - 1) = 2 * cohenDenom := by
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
      exact padeIntegral_half_and_three_halves.2.2.1
    rw [continuumValue_half, hkm12] at hr
    obtain ⟨hp, hq⟩ := cohen_conv_scaling n
    have hmk_eq : convDen cohenCoeffA cohenCoeffB n -
        cohenDenom * convNum cohenCoeffA cohenCoeffB n =
        4 * (-8 : ℝ) ^ n * ((2 * n + 3).factorial : ℝ) * masterKernel ((n : ℝ) + 1 / 2) := by
      simp only [convDen, convNum, hp, hq]
      have hlhs : (4 : ℝ) ^ n * convDenAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1) -
          cohenDenom * ((4 : ℝ) ^ (n + 1) *
            convNumAux (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) (n + 1)) =
          4 * (4 : ℝ) ^ n * shiftMinimalSol (1 / 2) (n + 1) := by
        rw [hr]; field_simp [ne_of_gt hc_pos]; ring
      rw [hlhs]
      simp only [shiftMinimalSol, prod_half_eq_factorial]
      rw [show (-8 : ℝ) ^ n = (4 : ℝ) ^ n * (-2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
      ring
    refine ⟨?_, hmk_eq⟩
    rw [hmk_eq, master_kernel_factorization_and_recurrence.1 ((n : ℝ) + 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      show 2 * n + 3 = (2 * n + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  -- Strict alternating even/odd bracketing
  have hbr : ∀ m : ℕ,
      evalCF cohenCoeffA cohenCoeffB (2 * m) <
        evalCF cohenCoeffA cohenCoeffB (2 * (m + 1)) ∧
      evalCF cohenCoeffA cohenCoeffB (2 * m) < 1 / cohenDenom ∧
      1 / cohenDenom < evalCF cohenCoeffA cohenCoeffB (2 * m + 1) ∧
      evalCF cohenCoeffA cohenCoeffB (2 * (m + 1) + 1) <
        evalCF cohenCoeffA cohenCoeffB (2 * m + 1) := by
    intro m
    obtain ⟨h1, h2, h3, h4⟩ := hbrackH m
    have h4c : 4 * (1 / (4 * cohenDenom)) = 1 / cohenDenom := by field_simp [ne_of_gt hc_pos]
    simp only [heval_scale]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- Euler-Wallis telescoping series
  have hprodC : ∀ n : ℕ, ∏ k ∈ Finset.range (n + 1), cohenCoeffB (k + 1) =
      (8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2 := by
    intro n
    have hsc : ∏ k ∈ Finset.range (n + 1), cohenCoeffB (k + 1) =
        ∏ k ∈ Finset.range (n + 1), (16 * shiftCoeffB (1 / 2) (k + 1)) :=
      Finset.prod_congr rfl (fun k _ => (cohen_eq_scaled_half (k + 1)).2 (by omega))
    rw [hsc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      shift_prod_b_eq (1 / 2) (n + 1), prod_half_eq_factorial n, zpow_neg, zpow_natCast]
    have h16 : (16 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1))⁻¹ = (8 : ℝ) ^ (n + 1) := by
      rw [← inv_pow, ← mul_pow]; norm_num
    rw [← mul_assoc, h16]
  have hqC : ∀ n, 0 < convDen cohenCoeffA cohenCoeffB n :=
    fun n => (euler_wallis_identity haC hbC n).1
  have hsumC : Summable (fun n : ℕ =>
      ‖(-1 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
        (convDen cohenCoeffA cohenCoeffB n * convDen cohenCoeffA cohenCoeffB (n + 1))‖) := by
    let t : ℕ → ℝ := fun n =>
      ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
        (convDen cohenCoeffA cohenCoeffB n * convDen cohenCoeffA cohenCoeffB (n + 1))
    have ht_step : ∀ n : ℕ, t (n + 1) ≤ (1 / 2 : ℝ) * t n := by
      intro n
      have hq1 : cohenCoeffA (n + 1) * convDen cohenCoeffA cohenCoeffB n ≤
          convDen cohenCoeffA cohenCoeffB (n + 1) := by
        cases n with
        | zero => simp [convDen, convDenAux]
        | succ m =>
          change cohenCoeffA (m + 2) * convDen cohenCoeffA cohenCoeffB (m + 1) ≤
            cohenCoeffA (m + 2) * convDen cohenCoeffA cohenCoeffB (m + 1) +
              cohenCoeffB (m + 2) * convDen cohenCoeffA cohenCoeffB m
          nlinarith [hbC (m + 2) (by omega), hqC m]
      have hab : cohenCoeffB (n + 2) ≤ cohenCoeffA (n + 2) * cohenCoeffA (n + 1) := by
        simp only [cohenCoeffA, cohenCoeffB, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        have hm : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hdiff : (28 * ((n : ℝ) + 2) ^ 2 + 96 * ((n : ℝ) + 2) + 69) *
              (28 * ((n : ℝ) + 1) ^ 2 + 96 * ((n : ℝ) + 1) + 69) -
            32 * ((n : ℝ) + 2) ^ 2 * (2 * ((n : ℝ) + 2) + 1) ^ 2 =
            656 * (n : ℝ) ^ 4 + 8928 * (n : ℝ) ^ 3 + 43592 * (n : ℝ) ^ 2 +
              91080 * (n : ℝ) + 68789 := by ring
        nlinarith [pow_nonneg hm 3, pow_nonneg hm 4]
      have hq2 : 2 * cohenCoeffB (n + 2) * convDen cohenCoeffA cohenCoeffB n ≤
          convDen cohenCoeffA cohenCoeffB (n + 2) := by
        have hrec2 : convDen cohenCoeffA cohenCoeffB (n + 2) =
            cohenCoeffA (n + 2) * convDen cohenCoeffA cohenCoeffB (n + 1) +
              cohenCoeffB (n + 2) * convDen cohenCoeffA cohenCoeffB n := rfl
        have hmul : cohenCoeffB (n + 2) * convDen cohenCoeffA cohenCoeffB n ≤
            cohenCoeffA (n + 2) * convDen cohenCoeffA cohenCoeffB (n + 1) :=
          calc cohenCoeffB (n + 2) * convDen cohenCoeffA cohenCoeffB n
              ≤ cohenCoeffA (n + 2) * cohenCoeffA (n + 1) * convDen cohenCoeffA cohenCoeffB n :=
                mul_le_mul_of_nonneg_right hab (le_of_lt (hqC n))
            _ = cohenCoeffA (n + 2) * (cohenCoeffA (n + 1) * convDen cohenCoeffA cohenCoeffB n) :=
                by ring
            _ ≤ cohenCoeffA (n + 2) * convDen cohenCoeffA cohenCoeffB (n + 1) :=
                mul_le_mul_of_nonneg_left hq1 (le_of_lt (haC (n + 2) (by omega)))
        linarith
      have hfac : (8 : ℝ) ^ (n + 2) * ((2 * (n + 1) + 3).factorial : ℝ) ^ 2 =
          cohenCoeffB (n + 2) * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) := by
        rw [← hprodC (n + 1), ← hprodC n, Finset.prod_range_succ]; ring
      have hb2 : 0 < cohenCoeffB (n + 2) := by
        simp only [cohenCoeffB, Nat.cast_add, Nat.cast_ofNat]; positivity
      simp only [t]; rw [hfac]
      have h0 := hqC n; have h1 := hqC (n + 1); have h2 := hqC (n + 2)
      calc cohenCoeffB (n + 2) * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
              (convDen cohenCoeffA cohenCoeffB (n + 1) * convDen cohenCoeffA cohenCoeffB (n + 2))
          ≤ cohenCoeffB (n + 2) * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
              (convDen cohenCoeffA cohenCoeffB (n + 1) *
                (2 * cohenCoeffB (n + 2) * convDen cohenCoeffA cohenCoeffB n)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hq2 (le_of_lt h1))
        _ = (1 / 2 : ℝ) * (((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
              (convDen cohenCoeffA cohenCoeffB n * convDen cohenCoeffA cohenCoeffB (n + 1))) := by
            field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt hb2]
    have hle : ∀ n : ℕ, t n ≤ t 0 * (1 / 2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [pow_succ]; linarith [ht_step m]
    refine (Summable.of_nonneg_of_le (fun n => by
      have := hqC n; have := hqC (n + 1); simp only [t]; positivity) hle
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (t 0))).congr
      (fun n => ?_)
    have h0 := hqC n; have h1 := hqC (n + 1)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_pos (mul_pos h0 h1)]
  have hserC : HasSum (fun n : ℕ =>
        (-1 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
          (convDen cohenCoeffA cohenCoeffB n * convDen cohenCoeffA cohenCoeffB (n + 1)))
      (1 / cohenDenom - 69) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumC]
    have htel : ∀ N : ℕ,
        (∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
            (convDen cohenCoeffA cohenCoeffB n * convDen cohenCoeffA cohenCoeffB (n + 1))) =
        evalCF cohenCoeffA cohenCoeffB N - 69 := by
      intro N
      have hterm : ∀ n : ℕ,
          (-1 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) /
            (convDen cohenCoeffA cohenCoeffB n * convDen cohenCoeffA cohenCoeffB (n + 1)) =
          evalCF cohenCoeffA cohenCoeffB (n + 1) - evalCF cohenCoeffA cohenCoeffB n := by
        intro n
        obtain ⟨hq0, he0, _⟩ := euler_wallis_identity haC hbC n
        obtain ⟨hq1, he1, hw1⟩ := euler_wallis_identity haC hbC (n + 1)
        rw [he1, he0, div_sub_div _ _ (ne_of_gt hq1) (ne_of_gt hq0)]
        have hw1' : convNum cohenCoeffA cohenCoeffB (n + 1) *
              convDen cohenCoeffA cohenCoeffB n -
            convDen cohenCoeffA cohenCoeffB (n + 1) *
              convNum cohenCoeffA cohenCoeffB n =
            (-1 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * ((2 * n + 3).factorial : ℝ) ^ 2) := by
          rw [hprodC n, show (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n by
            rw [pow_succ, pow_succ]; ring] at hw1
          simp only [convNum, convDen]; linarith
        rw [hw1', mul_comm (convDen cohenCoeffA cohenCoeffB n)]
      rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_range_sub]
      simp [evalCF, evalCFTail, cohenCoeffA]
    simp_rw [htel]
    exact htend.sub_const 69
  exact ⟨htend, hdual, hrem, hbr, hserC⟩

/-! ## Section 6: Saddle-point Laplace asymptotic, global sandwich, sharp bounds, and Pincherle -/

private theorem gaussian_fourth_moment {a : ℝ} (ha : 0 < a) :
    (∫ z in Set.Ioi (0 : ℝ), z ^ 4 * Real.exp (-a * z ^ 2)) =
      3 * √Real.pi / (8 * a ^ (5 / 2 : ℝ)) := by
  let P : ℝ → ℝ := fun z => -(z ^ 3 / (2 * a) + 3 * z / (4 * a ^ 2)) * Real.exp (-a * z ^ 2)
  let dP : ℝ → ℝ := fun z => (z ^ 4 - 3 / (4 * a ^ 2)) * Real.exp (-a * z ^ 2)
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt P (dP z) z := by
    intro z _
    have dq : HasDerivAt (fun t : ℝ => -(t ^ 3 / (2 * a) + 3 * t / (4 * a ^ 2)))
        (-(3 * z ^ 2 / (2 * a) + 3 / (4 * a ^ 2))) z := by
      have d1 := ((hasDerivAt_id' z).pow 3).div_const (2 * a)
      have d2 := ((hasDerivAt_id' z).const_mul 3).div_const (4 * a ^ 2)
      exact ((d1.add d2).neg).congr_deriv (by ring)
    have de : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        (Real.exp (-a * z ^ 2) * (-2 * a * z)) z := by
      have d1 := (hasDerivAt_pow 2 z).const_mul (-a)
      exact d1.exp.congr_deriv (by ring)
    refine (dq.mul de).congr_deriv ?_
    simp only [dP]
    field_simp [ne_of_gt ha]; ring
  -- Bound z ^ k * exp (-a * z ^ 2) by exp (-(a/2) * z ^ 2) for large z via exp (u) >= u^3 / 6
  have hpow_exp_tendsto : ∀ k : ℕ,
      Filter.Tendsto (fun z : ℝ => z ^ k * Real.exp (-a * z ^ 2)) Filter.atTop (nhds 0) := by
    intro k
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hsc : Filter.Tendsto (fun z : ℝ => a * z) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
    have h1 := (h0.comp hsc).div_const (a ^ k)
    rw [zero_div] at h1
    refine squeeze_zero' (by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
      positivity) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with z hz
    simp only [Function.comp_apply]
    have hle : -a * z ^ 2 ≤ -(a * z) := by nlinarith [mul_le_mul_of_nonneg_left hz (le_of_lt ha)]
    have hexp : Real.exp (-a * z ^ 2) ≤ Real.exp (-(a * z)) := Real.exp_le_exp.mpr hle
    have hcancel : (a * z) ^ k * Real.exp (-(a * z)) / a ^ k = z ^ k * Real.exp (-(a * z)) := by
      rw [mul_pow]; field_simp [pow_ne_zero k (ne_of_gt ha)]
    rw [hcancel]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hP_top : Filter.Tendsto P Filter.atTop (nhds 0) := by
    have h3 := (hpow_exp_tendsto 3).div_const (2 * a)
    have h1 := ((hpow_exp_tendsto 1).const_mul 3).div_const (4 * a ^ 2)
    have hsum := (h3.add h1).neg
    simp only [zero_div, mul_zero, add_zero, neg_zero] at hsum
    refine hsum.congr (fun z => ?_)
    simp only [P, pow_one]; ring
  have hg_int : MeasureTheory.IntegrableOn (fun z : ℝ => Real.exp (-a * z ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hz4_int : MeasureTheory.IntegrableOn
      (fun z : ℝ => z ^ 4 * Real.exp (-a * z ^ 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun z : ℝ => (24 / (a / 2) ^ 2 : ℝ) * Real.exp (-(a / 2) * z ^ 2)) (Set.Ioi 0) :=
      ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul _).integrableOn
    refine hdom.mono' (by fun_prop) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with z (hz : 0 < z)
    rw [Real.norm_of_nonneg (by positivity)]
    have hfac : (a / 2) ^ 2 * z ^ 4 / 24 ≤ Real.exp ((a / 2) * z ^ 2) := by
      have hu : 0 ≤ (a / 2) * z ^ 2 := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hu 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hsum
      have : (a / 2) ^ 2 * z ^ 4 / 2 ≤ Real.exp ((a / 2) * z ^ 2) := by
        have hsq : ((a / 2) * z ^ 2) ^ 2 / 2 = (a / 2) ^ 2 * z ^ 4 / 2 := by ring
        linarith [pow_nonneg hu 1, sq_nonneg ((a / 2) * z ^ 2)]
      have : 0 ≤ (a / 2) ^ 2 * z ^ 4 := by positivity
      linarith
    have h1 : z ^ 4 ≤ (24 / (a / 2) ^ 2) * Real.exp ((a / 2) * z ^ 2) := by
      have hap : 0 < (a / 2) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hap]
      linarith
    calc z ^ 4 * Real.exp (-a * z ^ 2)
        ≤ (24 / (a / 2) ^ 2) * Real.exp ((a / 2) * z ^ 2) * Real.exp (-a * z ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = (24 / (a / 2) ^ 2) * Real.exp (-(a / 2) * z ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hdP_int : MeasureTheory.IntegrableOn dP (Set.Ioi 0) := by
    have h := hz4_int.sub (hg_int.const_mul (3 / (4 * a ^ 2)))
    exact h.congr_fun (fun z _ => by simp only [dP, Pi.sub_apply]; ring) measurableSet_Ioi
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdP_int hP_top
  have hP0 : P 0 = 0 := by simp [P]
  rw [hP0, sub_zero] at hftc
  have hsplit : (∫ z in Set.Ioi (0 : ℝ), dP z) =
      (∫ z in Set.Ioi (0 : ℝ), z ^ 4 * Real.exp (-a * z ^ 2)) -
        (3 / (4 * a ^ 2)) * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-a * z ^ 2)) := by
    have heq : (∫ z in Set.Ioi (0 : ℝ), dP z) =
        ∫ z in Set.Ioi (0 : ℝ),
          (z ^ 4 * Real.exp (-a * z ^ 2) - (3 / (4 * a ^ 2)) * Real.exp (-a * z ^ 2)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun z _ => by simp only [dP]; ring)
    rw [heq, MeasureTheory.integral_sub hz4_int (hg_int.const_mul _),
      MeasureTheory.integral_const_mul]
  rw [hsplit, integral_gaussian_Ioi a] at hftc
  have hval : (∫ z in Set.Ioi (0 : ℝ), z ^ 4 * Real.exp (-a * z ^ 2)) =
      (3 / (4 * a ^ 2)) * (√(Real.pi / a) / 2) := by linarith
  rw [hval, Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_eq_rpow]
  have ha52 : a ^ (5 / 2 : ℝ) = a ^ 2 * a ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; congr 1; norm_num
  rw [ha52]
  have hane : a ≠ 0 := ne_of_gt ha
  have hap : a ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
  rw [Real.sqrt_eq_rpow]
  field_simp [hane, hap]; norm_num

private theorem gaussian_fourth_moment_interval_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫ z in (0 : ℝ)..d, z ^ 4 * Real.exp (-a * z ^ 2)) ≤
      3 * √Real.pi / (8 * a ^ (5 / 2 : ℝ)) := by
  rw [← gaussian_fourth_moment ha, intervalIntegral.integral_of_le (le_of_lt hd)]
  have hint : MeasureTheory.IntegrableOn
      (fun z : ℝ => z ^ 4 * Real.exp (-a * z ^ 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun z : ℝ => (24 / (a / 2) ^ 2 : ℝ) * Real.exp (-(a / 2) * z ^ 2)) (Set.Ioi 0) :=
      ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul _).integrableOn
    refine hdom.mono' (by fun_prop) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with z (hz : 0 < z)
    rw [Real.norm_of_nonneg (by positivity)]
    have hu : 0 ≤ (a / 2) * z ^ 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hsum
    have h2 : (a / 2) ^ 2 * z ^ 4 / 2 ≤ Real.exp ((a / 2) * z ^ 2) := by
      have : ((a / 2) * z ^ 2) ^ 2 / 2 = (a / 2) ^ 2 * z ^ 4 / 2 := by ring
      linarith
    have h1 : z ^ 4 ≤ (24 / (a / 2) ^ 2) * Real.exp ((a / 2) * z ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : 0 ≤ (a / 2) ^ 2 * z ^ 4 := by positivity
      linarith
    calc z ^ 4 * Real.exp (-a * z ^ 2)
        ≤ (24 / (a / 2) ^ 2) * Real.exp ((a / 2) * z ^ 2) * Real.exp (-a * z ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact MeasureTheory.setIntegral_mono_set hint
    (Filter.Eventually.of_forall fun z => by positivity)
    (Filter.Eventually.of_forall fun z (hz : z ∈ Set.Ioc 0 d) => hz.1)

private theorem gaussian_fourth_moment_tail_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    3 * √Real.pi / (8 * a ^ (5 / 2 : ℝ)) -
      (∫ z in (0 : ℝ)..d, z ^ 4 * Real.exp (-a * z ^ 2)) ≤
      (24 / (a / 2) ^ 2) * Real.exp (-(a / 4) * d ^ 2) *
        (√(Real.pi / (a / 4)) / 2) := by
  rw [← gaussian_fourth_moment ha, intervalIntegral.integral_of_le (le_of_lt hd)]
  let f : ℝ → ℝ := fun z => z ^ 4 * Real.exp (-a * z ^ 2)
  have hdom : ∀ z : ℝ, 0 < z →
      f z ≤ (24 / (a / 2) ^ 2) * Real.exp (-(a / 2) * z ^ 2) := by
    intro z _
    have hu : 0 ≤ (a / 2) * z ^ 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hsum
    have h2 : (a / 2) ^ 2 * z ^ 4 / 2 ≤ Real.exp ((a / 2) * z ^ 2) := by
      have : ((a / 2) * z ^ 2) ^ 2 / 2 = (a / 2) ^ 2 * z ^ 4 / 2 := by ring
      linarith
    have h1 : z ^ 4 ≤ (24 / (a / 2) ^ 2) * Real.exp ((a / 2) * z ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : 0 ≤ (a / 2) ^ 2 * z ^ 4 := by positivity
      linarith
    calc f z ≤ (24 / (a / 2) ^ 2) * Real.exp ((a / 2) * z ^ 2) * Real.exp (-a * z ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    refine (((integrable_exp_neg_mul_sq (half_pos ha)).const_mul
      (24 / (a / 2) ^ 2)).integrableOn).mono' (by fun_prop) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with z (hz : 0 < z)
    rw [Real.norm_of_nonneg (by simp only [f]; positivity)]
    exact hdom z hz
  have hunion : Set.Ioc (0 : ℝ) d ∪ Set.Ioi d = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hd)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) d) (Set.Ioi d) := Set.Ioc_disjoint_Ioi_same
  have hsplit : (∫ z in Set.Ioi (0 : ℝ), f z) - (∫ z in Set.Ioc (0 : ℝ) d, f z) =
      ∫ z in Set.Ioi d, f z := by
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set (fun z hz => hz.1))
      (hf_int.mono_set (fun z (hz : d < z) => lt_trans hd hz))]
    ring
  rw [hsplit]
  let B : ℝ → ℝ := fun z =>
    (24 / (a / 2) ^ 2) * Real.exp (-(a / 4) * d ^ 2) * Real.exp (-(a / 4) * z ^ 2)
  have hB_int : MeasureTheory.IntegrableOn B (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).integrableOn
  calc (∫ z in Set.Ioi d, f z)
      ≤ ∫ z in Set.Ioi d, B z := by
        refine MeasureTheory.setIntegral_mono_on
          (hf_int.mono_set (fun z (hz : d < z) => lt_trans hd hz))
          (hB_int.mono_set (fun z (hz : d < z) => lt_trans hd hz)) measurableSet_Ioi ?_
        intro z (hz : d < z)
        calc f z ≤ (24 / (a / 2) ^ 2) * Real.exp (-(a / 2) * z ^ 2) := hdom z (lt_trans hd hz)
          _ = (24 / (a / 2) ^ 2) * Real.exp (-(a / 4) * z ^ 2) *
                Real.exp (-(a / 4) * z ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ B z := by
              simp only [B]
              have hle : -(a / 4) * z ^ 2 ≤ -(a / 4) * d ^ 2 := by
                have : d ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith) (le_of_lt hz)
                nlinarith
              have hexp := Real.exp_le_exp.mpr hle
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (by positivity))
                (le_of_lt (Real.exp_pos _))
    _ ≤ ∫ z in Set.Ioi (0 : ℝ), B z :=
        MeasureTheory.setIntegral_mono_set hB_int
          (Filter.Eventually.of_forall fun z => by simp only [B]; positivity)
          (Filter.Eventually.of_forall fun z (hz : d < z) => lt_trans hd hz)
    _ = (24 / (a / 2) ^ 2) * Real.exp (-(a / 4) * d ^ 2) *
          (√(Real.pi / (a / 4)) / 2) := by
        simp only [B]
        rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi (a / 4)]

private theorem masterKernel_bY_bounds {d eta y : ℝ}
    (hd_le12 : d ≤ 1 / 2)
    (hqd' : 9 / (4 - d) ^ 2 + 2 * d ^ 2 < 9 / 16 + eta)
    (hone_sub : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.exp (-(t + 2 * t ^ 2)) ≤ 1 - t)
    (hy : y ∈ Set.Icc (0 : ℝ) d) :
    Real.exp (-(9 / 16 + eta) * y ^ 2) ≤ 1 - 9 * y ^ 2 / (4 - y) ^ 2 ∧
      1 - 9 * y ^ 2 / (4 - y) ^ 2 ≤ Real.exp (-(9 / 16 : ℝ) * y ^ 2) := by
  have hy0 : 0 ≤ y := hy.1
  have hyd : y ≤ d := hy.2
  have h4pos : 0 < 4 - y := by linarith
  have h4d : 0 < 4 - d := by linarith
  have hup : 1 - 9 * y ^ 2 / (4 - y) ^ 2 ≤ Real.exp (-(9 / 16 : ℝ) * y ^ 2) := by
    have hge : (9 / 16 : ℝ) * y ^ 2 ≤ 9 * y ^ 2 / (4 - y) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h4pos)]
      have h4 : (4 - y) ^ 2 ≤ 16 := by nlinarith
      nlinarith [sq_nonneg y]
    linarith [Real.add_one_le_exp (-(9 / 16 : ℝ) * y ^ 2)]
  refine ⟨?_, hup⟩
  let t : ℝ := 9 * y ^ 2 / (4 - y) ^ 2
  have ht0 : 0 ≤ t := div_nonneg (by positivity) (sq_nonneg _)
  have ht12 : t ≤ 1 / 2 := by
    simp only [t]; rw [div_le_iff₀ (sq_pos_of_pos h4pos)]; nlinarith
  refine le_trans (Real.exp_le_exp.mpr ?_) (hone_sub t ht0 ht12)
  have ht_le : t ≤ (9 / (4 - d) ^ 2) * y ^ 2 := by
    simp only [t]; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h4d)
      (sq_le_sq' (by linarith) (by linarith))
  have ht_le1 : t ≤ y ^ 2 := by
    simp only [t]; rw [div_le_iff₀ (sq_pos_of_pos h4pos)]; nlinarith [sq_nonneg y]
  have ht2_le : 2 * t ^ 2 ≤ 2 * d ^ 2 * y ^ 2 := by
    have h1 : t ^ 2 ≤ y ^ 2 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith) hyd
    nlinarith [sq_nonneg y]
  have hsum : t + 2 * t ^ 2 ≤ (9 / 16 + eta) * y ^ 2 := by nlinarith [sq_nonneg y]
  linarith

private noncomputable def laplaceGY (y : ℝ) : ℝ :=
  √(((1 - y) / 3) * (1 - (1 - y) / 3)) /
    ((1 + (1 - y) / 3) ^ 2 * (2 - y) ^ (3 / 2 : ℝ) *
      (√(1 - (1 - y) / 3) * (2 - y) ^ (3 / 2 : ℝ) + 4 * √((1 - y) / 3)))

private noncomputable def laplaceBY (y : ℝ) : ℝ :=
  1 - 9 * y ^ 2 / (4 - y) ^ 2

private theorem laplaceGY_props :
    ContinuousOn laplaceGY (Set.Icc 0 1) ∧
    laplaceGY 0 = 3 * √3 / 256 ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ laplaceGY y ∧ laplaceGY y ≤ 1) ∧
    (∀ x : ℝ, 0 < x →
      (8 : ℝ) ^ x * masterKernel x =
        (1 / 3 : ℝ) * ∫ y in (0 : ℝ)..1, laplaceBY y ^ x * y ^ 4 * laplaceGY y) := by
  let gY : ℝ → ℝ := laplaceGY
  let bY : ℝ → ℝ := laplaceBY
  let g0 : ℝ := 3 * √3 / 256
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgY_cont : ContinuousOn gY (Set.Icc 0 1) := by
    dsimp only [gY]; unfold laplaceGY
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (ContinuousOn.mul (by fun_prop) (by fun_prop)).sqrt
    · refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) ?_
      · exact (continuousOn_const.sub continuousOn_id).rpow_const
          (fun y hy => Or.inl (ne_of_gt (show (0 : ℝ) < 2 - y by linarith [hy.2])))
      · refine ContinuousOn.add (ContinuousOn.mul ((by fun_prop :
            ContinuousOn (fun y : ℝ => 1 - (1 - y) / 3) (Set.Icc 0 1)).sqrt) ?_)
          (continuousOn_const.mul ((by fun_prop :
            ContinuousOn (fun y : ℝ => (1 - y) / 3) (Set.Icc 0 1)).sqrt))
        exact (continuousOn_const.sub continuousOn_id).rpow_const
          (fun y hy => Or.inl (ne_of_gt (show (0 : ℝ) < 2 - y by linarith [hy.2])))
    · intro y hy
      have h1 : 0 < (1 + (1 - y) / 3) ^ 2 := sq_pos_of_pos (by linarith [hy.2])
      have h2 : 0 < (2 - y) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith [hy.2]) _
      have h3 : 0 < √(1 - (1 - y) / 3) := Real.sqrt_pos.mpr (by linarith [hy.1])
      have h4 : 0 ≤ 4 * √((1 - y) / 3) := by positivity
      exact ne_of_gt (mul_pos (mul_pos h1 h2) (by nlinarith))
  have hgY_zero : gY 0 = g0 := by
    simp only [gY, laplaceGY, g0]
    have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
      rw [Real.sqrt_eq_rpow, show (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hnum : √(((1 - (0 : ℝ)) / 3) * (1 - (1 - 0) / 3)) = √2 / 3 := by
      rw [show ((1 - (0 : ℝ)) / 3) * (1 - (1 - 0) / 3) = 2 / 9 by norm_num,
        Real.sqrt_div (by norm_num), show √(9 : ℝ) = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hs23 : √(1 - (1 - (0 : ℝ)) / 3) = √2 / √3 := by
      rw [show 1 - (1 - (0 : ℝ)) / 3 = 2 / 3 by norm_num, Real.sqrt_div (by norm_num)]
    have hs13 : √((1 - (0 : ℝ)) / 3) = 1 / √3 := by
      rw [show (1 - (0 : ℝ)) / 3 = 1 / 3 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [hnum, hs23, hs13, show (2 : ℝ) - 0 = 2 by norm_num, h2_32,
      show (1 : ℝ) + (1 - 0) / 3 = 4 / 3 by norm_num]
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hbr : √2 / √3 * (2 * √2) + 4 * (1 / √3) = 8 / √3 := by
      field_simp [ne_of_gt hs3_pos]; nlinarith [hsq2]
    rw [hbr]
    field_simp [ne_of_gt hs3_pos, ne_of_gt hs2]
    nlinarith [hs3_sq]
  have hgY_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gY y ∧ gY y ≤ 1 := by
    intro y hy
    have hnn : 0 ≤ gY y := by
      simp only [gY, laplaceGY]
      have : 0 < 2 - y := by linarith [hy.2]
      have : 0 ≤ 1 - y := by linarith [hy.2]
      have : 0 < 1 - (1 - y) / 3 := by linarith [hy.1]
      positivity
    refine ⟨hnn, ?_⟩
    simp only [gY, laplaceGY]
    have h2y : (1 : ℝ) ≤ (2 - y) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [hy.2]) (by norm_num)
    have h1u : (1 : ℝ) ≤ (1 + (1 - y) / 3) ^ 2 := by nlinarith [hy.2]
    have hs23 : (1 / 2 : ℝ) ≤ √(1 - (1 - y) / 3) := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [hy.1])
    have hden : (1 / 2 : ℝ) ≤ (1 + (1 - y) / 3) ^ 2 * (2 - y) ^ (3 / 2 : ℝ) *
        (√(1 - (1 - y) / 3) * (2 - y) ^ (3 / 2 : ℝ) + 4 * √((1 - y) / 3)) := by
      have : 0 ≤ 4 * √((1 - y) / 3) := by positivity
      have : (1 / 2 : ℝ) ≤ √(1 - (1 - y) / 3) * (2 - y) ^ (3 / 2 : ℝ) + 4 * √((1 - y) / 3) := by
        nlinarith
      have : (1 : ℝ) ≤ (1 + (1 - y) / 3) ^ 2 * (2 - y) ^ (3 / 2 : ℝ) := by nlinarith
      nlinarith
    have hnum : √(((1 - y) / 3) * (1 - (1 - y) / 3)) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
    exact div_le_one_of_le₀ (le_trans hnum hden) (by linarith)
  -- Change of variables u = (1 - y) / 3 for x > 0
  have hK8_eq : ∀ x : ℝ, 0 < x →
      (8 : ℝ) ^ x * masterKernel x =
        (1 / 3 : ℝ) * ∫ y in (0 : ℝ)..1, bY y ^ x * y ^ 4 * gY y := by
    intro x hx
    let f : ℝ → ℝ := fun u => saddlePhi u ^ (x + 1 / 2) * foldWeight u
    have hcv := intervalIntegral.integral_comp_mul_deriv'
      (f := fun y : ℝ => (1 - y) / 3) (f' := fun _ : ℝ => -(1 / 3 : ℝ)) (g := f)
      (a := 0) (b := 1)
      (fun y _ => by
        exact (((hasDerivAt_id' y).const_sub (1 : ℝ)).div_const 3).congr_deriv (by norm_num))
      continuousOn_const
      (by
        have hsub : (fun y : ℝ => (1 - y) / 3) '' Set.uIcc 0 1 ⊆ Set.Icc 0 (1 / 3) := by
          rintro u ⟨y, hy, rfl⟩
          rw [Set.uIcc_of_le zero_le_one] at hy
          exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
        refine (ContinuousOn.mul ?_ foldWeight_continuousOn).mono hsub
        refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr (by linarith))
        unfold saddlePhi
        exact ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun u hu => pow_ne_zero 2 (ne_of_gt (by linarith [hu.1]))))
    rw [show ((1 : ℝ) - 0) / 3 = 1 / 3 by norm_num,
      show ((1 : ℝ) - 1) / 3 = 0 by norm_num] at hcv
    have hmk_eq : masterKernel x =
        (1 / 3 : ℝ) * ∫ y in (0 : ℝ)..1, f ((1 - y) / 3) := by
      change (∫ u in (0 : ℝ)..(1 / 3 : ℝ), f u) = _
      rw [intervalIntegral.integral_symm (1 / 3) 0, ← hcv,
        ← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      simp only [Function.comp_apply]; ring
    rw [hmk_eq, ← mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hb_eq : 8 * saddlePhi ((1 - y) / 3) = bY y := by
      have h4y : 4 - y ≠ 0 := by linarith [hy.2]
      have h1u : 1 + (1 - y) / 3 ≠ 0 := by linarith [hy.2]
      unfold saddlePhi; dsimp only [bY]; unfold laplaceBY
      have h4y2 : (4 - y) ^ 2 ≠ 0 := pow_ne_zero 2 h4y
      rw [show 1 + (1 - y) / 3 = (4 - y) / 3 by ring,
        show 1 - (1 - y) / 3 = (2 + y) / 3 by ring]
      field_simp [h4y, h4y2]; ring
    have hphi_nn : 0 ≤ saddlePhi ((1 - y) / 3) := by
      simp only [saddlePhi]
      have : 0 ≤ 1 - y := by linarith [hy.2]
      have : 0 ≤ 1 - (1 - y) / 3 := by linarith [hy.1]
      positivity
    simp only [f, foldWeight]
    have h8phi : (8 : ℝ) ^ x * saddlePhi ((1 - y) / 3) ^ x = bY y ^ x := by
      rw [← Real.mul_rpow (by norm_num) hphi_nn, hb_eq]
    rw [Real.rpow_add' hphi_nn (by linarith), ← mul_assoc, ← mul_assoc, h8phi,
      ← Real.sqrt_eq_rpow]
    have hsqp : √(saddlePhi ((1 - y) / 3)) =
        √(((1 - y) / 3) * (1 - (1 - y) / 3)) / (1 + (1 - y) / 3) := by
      simp only [saddlePhi]
      rw [Real.sqrt_div (by nlinarith [hy.1, hy.2]),
        Real.sqrt_sq (by linarith [hy.2])]
    rw [hsqp, show 1 - 3 * ((1 - y) / 3) = y by ring,
      show 1 + 3 * ((1 - y) / 3) = 2 - y by ring]
    simp only [gY, laplaceGY]
    have h1u_ne : 1 + (1 - y) / 3 ≠ 0 := by linarith [hy.2]
    have h2y_ne : (2 - y) ^ (3 / 2 : ℝ) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos (by linarith [hy.2]) _)
    have hbr_ne : √(1 - (1 - y) / 3) * (2 - y) ^ (3 / 2 : ℝ) + 4 * √((1 - y) / 3) ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg
        (mul_pos (Real.sqrt_pos.mpr (by linarith [hy.1]))
          (Real.rpow_pos_of_pos (by linarith [hy.2]) _)) (by positivity))
    field_simp [h1u_ne, h2y_ne, hbr_ne]
  exact ⟨hgY_cont, hgY_zero, hgY_bound, hK8_eq⟩

private theorem masterKernel_laplace_upper_bound
    {gY bY : ℝ → ℝ} {g0 clap eta d eps x : ℝ}
    (hgY_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gY y ∧ gY y ≤ 1)
    (hbY_eq : bY = laplaceBY)
    (hbY_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ bY y)
    (hgY_near : ∀ y ∈ Set.Icc (0 : ℝ) d, gY y ≤ (1 + eta) * g0)
    (hbY_hi : ∀ y ∈ Set.Icc (0 : ℝ) d, bY y ≤ Real.exp (-(9 / 16 : ℝ) * y ^ 2))
    (hint_all : ContinuousOn (fun y : ℝ => bY y ^ x * y ^ 4 * gY y) (Set.Icc 0 1))
    (hg0_pos : 0 < g0) (heta_pos : 0 < eta) (hd_pos : 0 < d) (hd_le12 : d ≤ 1 / 2)
    (hx_pos : 0 < x)
    (hclap_id : (1 / 3 : ℝ) * g0 * (3 * √Real.pi / (8 * (9 / 16 : ℝ) ^ (5 / 2 : ℝ))) = clap)
    (hup_eta : (1 + eta) * clap ≤ clap + eps / 2)
    (hX1' : (1 / 3 : ℝ) * x ^ (5 / 2 : ℝ) *
      Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) < eps / 2)
    (hsplit : (∫ y in (0 : ℝ)..1, bY y ^ x * y ^ 4 * gY y) =
      (∫ y in (0 : ℝ)..d, bY y ^ x * y ^ 4 * gY y) +
        (∫ y in d..1, bY y ^ x * y ^ 4 * gY y)) :
    x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) * ∫ y in (0 : ℝ)..1, bY y ^ x * y ^ 4 * gY y) <
      clap + eps := by
  let a1 : ℝ := (9 / 16 : ℝ) * x
  have ha1 : 0 < a1 := by simp only [a1]; positivity
  have hhead_le : (∫ y in (0 : ℝ)..d, bY y ^ x * y ^ 4 * gY y) ≤
      (1 + eta) * g0 * (3 * √Real.pi / (8 * a1 ^ (5 / 2 : ℝ))) := by
    calc (∫ y in (0 : ℝ)..d, bY y ^ x * y ^ 4 * gY y)
        ≤ ∫ y in (0 : ℝ)..d, (1 + eta) * g0 * (y ^ 4 * Real.exp (-a1 * y ^ 2)) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hd_pos)
            (hint_all.mono (fun y hy => by
              rw [Set.uIcc_of_le (le_of_lt hd_pos)] at hy
              exact ⟨hy.1, by linarith [hy.2]⟩)).intervalIntegrable
            (Continuous.intervalIntegrable (by fun_prop) _ _) (fun y hy => ?_)
          have hgy := hgY_near y hy
          have hby := hbY_hi y hy
          have hbx : bY y ^ x ≤ Real.exp (-a1 * y ^ 2) := by
            have h1 := Real.rpow_le_rpow (hbY_nn y ⟨hy.1, by linarith [hy.2]⟩) hby
              (le_of_lt hx_pos)
            rwa [← Real.exp_mul, show -(9 / 16 : ℝ) * y ^ 2 * x = -a1 * y ^ 2 by
              simp only [a1]; ring] at h1
          calc bY y ^ x * y ^ 4 * gY y
              ≤ (Real.exp (-a1 * y ^ 2) * y ^ 4) * ((1 + eta) * g0) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hbx (by positivity)) hgy
                  (hgY_bound y ⟨hy.1, by linarith [hy.2]⟩).1 (by positivity)
            _ = (1 + eta) * g0 * (y ^ 4 * Real.exp (-a1 * y ^ 2)) := by ring
      _ = (1 + eta) * g0 * ∫ y in (0 : ℝ)..d, y ^ 4 * Real.exp (-a1 * y ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (1 + eta) * g0 * (3 * √Real.pi / (8 * a1 ^ (5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (gaussian_fourth_moment_interval_le ha1 hd_pos)
            (by positivity)
  have htail_le : (∫ y in d..1, bY y ^ x * y ^ 4 * gY y) ≤
      Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) := by
    calc (∫ y in d..1, bY y ^ x * y ^ 4 * gY y)
        ≤ ∫ _ in d..1, Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_all.mono (fun y hy => by
              rw [Set.uIcc_of_le (by linarith)] at hy
              exact ⟨by linarith [hy.1], hy.2⟩)).intervalIntegrable
            intervalIntegrable_const (fun y hy => ?_)
          have h4 : (4 - y) ^ 2 ≤ 16 := by
            have hid4 : 16 - (4 - y) ^ 2 = y * (8 - y) := by ring
            have hnn4 : 0 ≤ y * (8 - y) :=
              mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])
            linarith
          have hd2y : d ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [hd_pos, hy.1]) hy.1
          have hby : bY y ≤ Real.exp (-((9 / 16 : ℝ) * d ^ 2)) := by
            rw [hbY_eq]; unfold laplaceBY
            have h4p : 0 < (4 - y) ^ 2 := pow_pos (by linarith [hy.2]) 2
            have h1 : (9 / 16 : ℝ) * d ^ 2 ≤ 9 * y ^ 2 / (4 - y) ^ 2 := by
              rw [le_div_iff₀ h4p]
              calc (9 / 16 : ℝ) * d ^ 2 * (4 - y) ^ 2
                  ≤ (9 / 16 : ℝ) * d ^ 2 * 16 :=
                    mul_le_mul_of_nonneg_left h4 (by positivity)
                _ = 9 * d ^ 2 := by ring
                _ ≤ 9 * y ^ 2 := by linarith
            linarith [Real.add_one_le_exp (-((9 / 16 : ℝ) * d ^ 2))]
          have hbx : bY y ^ x ≤ Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) := by
            have h1 := Real.rpow_le_rpow (hbY_nn y ⟨by linarith [hy.1], hy.2⟩) hby
              (le_of_lt hx_pos)
            rwa [← Real.exp_mul] at h1
          have hy4 : y ^ 4 ≤ 1 := pow_le_one₀ (by linarith [hy.1]) hy.2
          have hgy := (hgY_bound y ⟨by linarith [hy.1], hy.2⟩).2
          have hy4g : y ^ 4 * gY y ≤ 1 :=
            mul_le_one₀ hy4 (hgY_bound y ⟨by linarith [hy.1], hy.2⟩).1 hgy
          calc bY y ^ x * y ^ 4 * gY y = bY y ^ x * (y ^ 4 * gY y) := by ring
            _ ≤ Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) * 1 :=
                mul_le_mul hbx hy4g
                  (mul_nonneg (by positivity) (hgY_bound y ⟨by linarith [hy.1], hy.2⟩).1)
                  (le_of_lt (Real.exp_pos _))
            _ = _ := mul_one _
      _ = (1 - d) * Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) := by simp
      _ ≤ Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) :=
          mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) (by linarith)
  have hmain : x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) *
      ((1 + eta) * g0 * (3 * √Real.pi / (8 * a1 ^ (5 / 2 : ℝ))))) =
      (1 + eta) * clap := by
    simp only [a1]
    rw [Real.mul_rpow (by norm_num) (le_of_lt hx_pos), ← hclap_id]
    have hxp : x ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx_pos _)
    have h1 : (9 / 16 : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [hxp, h1]
  have hcomb : x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) * ∫ y in (0 : ℝ)..1, bY y ^ x * y ^ 4 * gY y) ≤
      (1 + eta) * clap +
        (1 / 3 : ℝ) * x ^ (5 / 2 : ℝ) * Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hhead_le htail_le)
        (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ))
    linarith [hmain]
  linarith

private theorem masterKernel_laplace :
    Filter.Tendsto
      (fun x : ℝ => x ^ (5 / 2 : ℝ) * (8 : ℝ) ^ x * masterKernel x)
      Filter.atTop (nhds (√Real.pi / (54 * √3))) := by
  obtain ⟨hgY_cont, hgY_zero, hgY_bound, hK8_eq⟩ := laplaceGY_props
  let gY : ℝ → ℝ := laplaceGY
  let bY : ℝ → ℝ := laplaceBY
  let g0 : ℝ := 3 * √3 / 256
  let clap : ℝ := √Real.pi / (54 * √3)
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_pos : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hg0_pos : 0 < g0 := by simp only [g0]; positivity
  have hclap_pos : 0 < clap := by simp only [clap]; positivity
  have hclap_id : (1 / 3 : ℝ) * g0 *
      (3 * √Real.pi / (8 * (9 / 16 : ℝ) ^ (5 / 2 : ℝ))) = clap := by
    have h916 : (9 / 16 : ℝ) ^ (5 / 2 : ℝ) = 243 / 1024 := by
      rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num,
        ← Real.rpow_natCast (3 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      norm_num
    rw [h916]; simp only [g0, clap]
    have hs3ne : (√3 : ℝ) ≠ 0 := ne_of_gt hs3_pos
    field_simp [hs3ne]; rw [hs3_sq]; ring
  have hlaplace : Filter.Tendsto
      (fun x : ℝ => x ^ (5 / 2 : ℝ) * (8 : ℝ) ^ x * masterKernel x)
      Filter.atTop (nhds clap) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    -- Choose small eta > 0 so that (1 + eta) * clap < clap + eps/2 and
    -- (1 - eta) * ((9/16) / (9/16 + eta))^(5/2) * clap > clap - eps/2
    have hlow_cont : ContinuousAt
        (fun e : ℝ => (1 - e) * ((9 / 16 : ℝ) / (9 / 16 + e)) ^ (5 / 2 : ℝ) * clap) 0 := by
      refine (ContinuousAt.mul (by fun_prop) (ContinuousAt.rpow_const ?_
        (Or.inr (by norm_num)))).mul continuousAt_const
      exact continuousAt_const.div (by fun_prop) (by norm_num)
    have hlow_0 : (1 - (0 : ℝ)) * ((9 / 16 : ℝ) / (9 / 16 + 0)) ^ (5 / 2 : ℝ) * clap = clap := by
      norm_num
    rw [Metric.continuousAt_iff] at hlow_cont
    obtain ⟨eta1, heta1_pos, heta1⟩ := hlow_cont (eps / 2) (half_pos heps)
    let eta : ℝ := min (min (1 / 4) (eta1 / 2)) (eps / (4 * clap))
    have heta_pos : 0 < eta := by positivity
    have heta_lt14 : eta ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hup_eta : (1 + eta) * clap ≤ clap + eps / 2 := by
      have h1 : eta ≤ eps / (4 * clap) := min_le_right _ _
      have h2 : eta * (4 * clap) ≤ eps := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hlo_eta : clap - eps / 2 <
        (1 - eta) * ((9 / 16 : ℝ) / (9 / 16 + eta)) ^ (5 / 2 : ℝ) * clap := by
      have hd : dist eta 0 < eta1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos heta_pos]
        have : eta ≤ eta1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have h := heta1 hd
      rw [hlow_0, Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    -- Choose delta in (0, 1/2) controlling gY and bY uniformly on [0, delta]
    have hg0_cont : ContinuousWithinAt gY (Set.Icc 0 1) 0 := hgY_cont 0 ⟨le_rfl, zero_le_one⟩
    rw [Metric.continuousWithinAt_iff] at hg0_cont
    obtain ⟨d1, hd1_pos, hd1⟩ := hg0_cont (eta * g0) (mul_pos heta_pos hg0_pos)
    -- For bY y = 1 - 9 y^2 / (4 - y)^2 >= exp (-(9/16 + eta) y^2):
    -- Note 1 - t >= exp (-t - t^2) for 0 <= t <= 1/2 (since log/exp: exp(-t-t^2) <= 1 - t):
    -- Lower exponential inequality exp(-t - 2 t^2) <= 1 - t for t in [0, 1/2]
    -- Elementary bound (1 - t)(1 + t + 2 t^2) = 1 + t^2 - 2 t^3 >= 1 for 0 <= t <= 1/2,
    -- Since 1 + u <= exp u, 1 + t + 2 t^2 <= exp(t + 2 t^2), so (1 - t) exp(t + 2 t^2) >= 1,
    -- implying 1 - t >= exp(-t - 2 t^2) on [0, 1/2].
    have hone_sub_ge_exp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.exp (-t - 2 * t ^ 2) ≤ 1 - t := by
      intro t ht0 ht12
      have h1 : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by
        have : (1 - t) * (1 + t + 2 * t ^ 2) - 1 = t ^ 2 * (1 - 2 * t) := by ring
        nlinarith [sq_nonneg t]
      have h2 : 1 + t + 2 * t ^ 2 ≤ Real.exp (t + 2 * t ^ 2) := by
        linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
      have h3 : 1 ≤ (1 - t) * Real.exp (t + 2 * t ^ 2) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
      have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos (-t - 2 * t ^ 2)))
      rwa [one_mul, mul_assoc, ← Real.exp_add, show t + 2 * t ^ 2 + (-t - 2 * t ^ 2) = 0 by ring,
        Real.exp_zero, mul_one] at h4
    -- For y in [0, d]: t = 9 y^2 / (4 - y)^2 satisfies t + 2 t^2 <= (9/16 + eta) y^2
    -- whenever 9 / (4 - d)^2 + 2 * d^2 <= 9/16 + eta.
    have hq_cont : ContinuousAt (fun d : ℝ => 9 / (4 - d) ^ 2 + 2 * d ^ 2) 0 :=
      (continuousAt_const.div (by fun_prop) (by norm_num)).add (by fun_prop)
    rw [Metric.continuousAt_iff] at hq_cont
    obtain ⟨d2, hd2_pos, hd2⟩ := hq_cont eta heta_pos
    let d : ℝ := min (min (1 / 2) (d1 / 2)) (d2 / 2)
    have hd_pos : 0 < d := by positivity
    have hd_le12 : d ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hgY_near : ∀ y ∈ Set.Icc (0 : ℝ) d,
        (1 - eta) * g0 ≤ gY y ∧ gY y ≤ (1 + eta) * g0 := by
      intro y hy
      have hyd : dist y 0 < d1 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
        have : d ≤ d1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith [hy.2]
      have h := hd1 ⟨hy.1, by linarith [hy.2]⟩ hyd
      change dist (laplaceGY y) (laplaceGY 0) < eta * g0 at h
      rw [hgY_zero, Real.dist_eq] at h
      obtain ⟨hl, hr⟩ := abs_lt.mp h
      change (1 - eta) * g0 ≤ laplaceGY y ∧ laplaceGY y ≤ (1 + eta) * g0
      rw [show (3 : ℝ) * √3 / 256 = g0 from rfl] at hl hr
      exact ⟨by linarith, by linarith⟩
    have hbY_bounds : ∀ y ∈ Set.Icc (0 : ℝ) d,
        Real.exp (-(9 / 16 + eta) * y ^ 2) ≤ bY y ∧
          bY y ≤ Real.exp (-(9 / 16 : ℝ) * y ^ 2) := by
      have hdd2 : dist d 0 < d2 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]
        have : d ≤ d2 / 2 := min_le_right _ _; linarith
      have hqd := (abs_lt.mp (by simpa [Real.dist_eq] using hd2 hdd2)).2
      have hqd' : 9 / (4 - d) ^ 2 + 2 * d ^ 2 < 9 / 16 + eta := by norm_num at hqd; linarith
      exact fun y hy => masterKernel_bY_bounds hd_le12 hqd'
        (fun t ht0 ht12 => by
          rw [show -(t + 2 * t ^ 2) = -t - 2 * t ^ 2 by ring]
          exact hone_sub_ge_exp t ht0 ht12) hy
    -- Tail decay: x^(5/2) * exp (-(9/64) d^2 x) -> 0 as x -> +infty
    let cexp : ℝ := (9 / 64 : ℝ) * d ^ 2
    have hcexp : 0 < cexp := by simp only [cexp]; positivity
    have htail1 : Filter.Tendsto
        (fun x : ℝ => (1 / 3 : ℝ) * x ^ (5 / 2 : ℝ) * Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x))
        Filter.atTop (nhds 0) := by
      have hc2 : 0 < (9 / 16 : ℝ) * d ^ 2 := by positivity
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
        (Filter.Tendsto.const_mul_atTop hc2 Filter.tendsto_id)
      have h1 := h0.div_const (3 * ((9 / 16 : ℝ) * d ^ 2) ^ 3)
      rw [zero_div] at h1
      refine squeeze_zero' (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx; positivity) ?_ h1
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      simp only [Function.comp_apply]
      have hx25 : x ^ (5 / 2 : ℝ) ≤ x ^ 3 := by
        rw [← Real.rpow_natCast x 3]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      have hrew : ((9 / 16 : ℝ) * d ^ 2 * x) ^ 3 * Real.exp (-((9 / 16 : ℝ) * d ^ 2 * x)) /
          (3 * ((9 / 16 : ℝ) * d ^ 2) ^ 3) =
          (1 / 3 : ℝ) * x ^ 3 * Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) := by
        rw [mul_pow]; field_simp [ne_of_gt hc2]
      dsimp only [id_eq]; rw [hrew]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
    have htail2 : Filter.Tendsto
        (fun x : ℝ => g0 * (24 / ((9 / 16 + eta) / 2) ^ 2) * √Real.pi *
          Real.exp (-cexp * x)) Filter.atTop (nhds 0) := by
      have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hcexp Filter.tendsto_id)).const_mul
        (g0 * (24 / ((9 / 16 + eta) / 2) ^ 2) * √Real.pi)
      rw [mul_zero] at h0
      exact h0.congr (fun x => by simp only [Function.comp_apply, id_eq, neg_mul])
    have hev1 := (Metric.tendsto_atTop.mp htail1) (eps / 2) (half_pos heps)
    have hgap_lo : 0 < (1 - eta) * ((9 / 16 : ℝ) / (9 / 16 + eta)) ^ (5 / 2 : ℝ) * clap -
        (clap - eps) := by linarith
    have hev2 := (Metric.tendsto_atTop.mp htail2) _ hgap_lo
    obtain ⟨X1, hX1⟩ := hev1
    obtain ⟨X2, hX2⟩ := hev2
    refine ⟨max 1 (max X1 X2), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx_pos : 0 < x := by linarith
    have hxX1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hxX2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    rw [Real.dist_eq, abs_lt]
    have hrepr : x ^ (5 / 2 : ℝ) * (8 : ℝ) ^ x * masterKernel x =
        x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) * ∫ y in (0 : ℝ)..1, bY y ^ x * y ^ 4 * gY y) := by
      rw [mul_assoc, hK8_eq x hx_pos]
    have hint_all : ContinuousOn (fun y : ℝ => bY y ^ x * y ^ 4 * gY y) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) hgY_cont
      refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr (le_of_lt hx_pos))
      dsimp only [bY]; unfold laplaceBY
      exact continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun y hy => pow_ne_zero 2 (ne_of_gt (by linarith [hy.2]))))
    have hsplit : (∫ y in (0 : ℝ)..1, bY y ^ x * y ^ 4 * gY y) =
        (∫ y in (0 : ℝ)..d, bY y ^ x * y ^ 4 * gY y) +
          (∫ y in d..1, bY y ^ x * y ^ 4 * gY y) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono (fun y hy => by
          rw [Set.uIcc_of_le (le_of_lt hd_pos)] at hy
          exact ⟨hy.1, by linarith [hy.2]⟩)).intervalIntegrable
        (hint_all.mono (fun y hy => by
          rw [Set.uIcc_of_le (by linarith)] at hy
          exact ⟨by linarith [hy.1], hy.2⟩)).intervalIntegrable).symm
    have hbY_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ bY y := by
      intro y hy
      dsimp only [bY]; unfold laplaceBY
      rw [sub_nonneg, div_le_one (by nlinarith [hy.2])]
      have hid : (4 - y) ^ 2 - 9 * y ^ 2 = 8 * (1 - y) * (2 + y) := by ring
      have hnn : 0 ≤ 8 * (1 - y) * (2 + y) :=
        mul_nonneg (by linarith [hy.2]) (by linarith [hy.1])
      linarith
    constructor
    · -- Lower bound > clap - eps
      have htail_nn : 0 ≤ ∫ y in d..1, bY y ^ x * y ^ 4 * gY y :=
        intervalIntegral.integral_nonneg (by linarith) (fun y hy =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (hbY_nn y ⟨by linarith [hy.1], hy.2⟩) _)
            (by positivity)) (hgY_bound y ⟨by linarith [hy.1], hy.2⟩).1)
      let a2 : ℝ := (9 / 16 + eta) * x
      have ha2 : 0 < a2 := by simp only [a2]; positivity
      have hhead_ge : (1 - eta) * g0 * (∫ y in (0 : ℝ)..d, y ^ 4 * Real.exp (-a2 * y ^ 2)) ≤
          ∫ y in (0 : ℝ)..d, bY y ^ x * y ^ 4 * gY y := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (le_of_lt hd_pos)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (hint_all.mono (fun y hy => by
            rw [Set.uIcc_of_le (le_of_lt hd_pos)] at hy
            exact ⟨hy.1, by linarith [hy.2]⟩)).intervalIntegrable
          (fun y hy => ?_)
        have hgy := (hgY_near y hy).1
        have hby := (hbY_bounds y hy).1
        have hbx : Real.exp (-a2 * y ^ 2) ≤ bY y ^ x := by
          have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hby (le_of_lt hx_pos)
          rwa [← Real.exp_mul, show -(9 / 16 + eta) * y ^ 2 * x = -a2 * y ^ 2 by
            simp only [a2]; ring] at h1
        have h1m : 0 ≤ 1 - eta := by linarith
        calc (1 - eta) * g0 * (y ^ 4 * Real.exp (-a2 * y ^ 2))
            = (Real.exp (-a2 * y ^ 2) * y ^ 4) * ((1 - eta) * g0) := by ring
          _ ≤ (bY y ^ x * y ^ 4) * gY y :=
              mul_le_mul (mul_le_mul_of_nonneg_right hbx (by positivity)) hgy
                (by positivity) (mul_nonneg (Real.rpow_nonneg
                  (hbY_nn y ⟨hy.1, by linarith [hy.2]⟩) _) (by positivity))
      have hgtail := gaussian_fourth_moment_tail_le ha2 hd_pos
      have hmain : x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) * ((1 - eta) * g0) *
          (3 * √Real.pi / (8 * a2 ^ (5 / 2 : ℝ)))) =
          (1 - eta) * ((9 / 16 : ℝ) / (9 / 16 + eta)) ^ (5 / 2 : ℝ) * clap := by
        simp only [a2]
        rw [Real.mul_rpow (by positivity) (le_of_lt hx_pos), ← hclap_id,
          Real.div_rpow (by norm_num) (by positivity)]
        have hxp : x ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx_pos _)
        have h1 : (9 / 16 : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := by positivity
        have h2 : (9 / 16 + eta) ^ (5 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [hxp, h1, h2]
      have herr_le : x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) * ((1 - eta) * g0) *
          ((24 / (a2 / 2) ^ 2) * Real.exp (-(a2 / 4) * d ^ 2) *
            (√(Real.pi / (a2 / 4)) / 2))) ≤
          g0 * (24 / ((9 / 16 + eta) / 2) ^ 2) * √Real.pi * Real.exp (-cexp * x) := by
        have h1m : 1 - eta ≤ 1 := by linarith
        have ha2_eq : (24 / (a2 / 2) ^ 2) * (√(Real.pi / (a2 / 4)) / 2) =
            (24 / ((9 / 16 + eta) / 2) ^ 2) * (√(Real.pi / ((9 / 16 + eta) / 4)) / 2) *
              x ^ (-(5 / 2 : ℝ)) := by
          simp only [a2]
          rw [show (9 / 16 + eta) * x / 2 = ((9 / 16 + eta) / 2) * x by ring,
            show (9 / 16 + eta) * x / 4 = ((9 / 16 + eta) / 4) * x by ring,
            mul_pow, Real.sqrt_div (le_of_lt Real.pi_pos),
            Real.sqrt_mul (by positivity),
            Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_eq_rpow x,
            Real.rpow_neg (le_of_lt hx_pos),
            show x ^ (5 / 2 : ℝ) = x ^ 2 * x ^ (1 / 2 : ℝ) by
              rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; norm_num]
          have hxp : x ^ 2 ≠ 0 := by positivity
          have hx12 : x ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx_pos _)
          field_simp [hxp, hx12]
        have hx_cancel : x ^ (5 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
        have hexp_le : Real.exp (-(a2 / 4) * d ^ 2) ≤ Real.exp (-cexp * x) := by
          refine Real.exp_le_exp.mpr ?_
          simp only [a2, cexp]
          have : 0 ≤ eta * x * d ^ 2 := by positivity
          linarith
        have hsq_le : (1 / 3 : ℝ) * (1 - eta) * (√(Real.pi / ((9 / 16 + eta) / 4)) / 2) ≤
            √Real.pi := by
          rw [Real.sqrt_div (le_of_lt Real.pi_pos)]
          have hden : (3 / 8 : ℝ) ≤ √((9 / 16 + eta) / 4) := by
            rw [show (3 / 8 : ℝ) = √(9 / 64) by
              rw [show (9 / 64 : ℝ) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by linarith)
          have hdiv : √Real.pi / √((9 / 16 + eta) / 4) ≤ √Real.pi / (3 / 8) :=
            div_le_div_of_nonneg_left (le_of_lt hpi_pos) (by norm_num) hden
          have h1m : 1 - eta ≤ 1 := by linarith
          have hdv0 : 0 ≤ √Real.pi / √((9 / 16 + eta) / 4) := by positivity
          have hm1 : (1 - eta) * (√Real.pi / √((9 / 16 + eta) / 4)) ≤
              1 * (√Real.pi / (3 / 8)) := mul_le_mul h1m hdiv hdv0 (by norm_num)
          linarith [hpi_pos]
        calc x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) * ((1 - eta) * g0) *
              ((24 / (a2 / 2) ^ 2) * Real.exp (-(a2 / 4) * d ^ 2) *
                (√(Real.pi / (a2 / 4)) / 2)))
            = g0 * (24 / ((9 / 16 + eta) / 2) ^ 2) *
                ((1 / 3 : ℝ) * (1 - eta) * (√(Real.pi / ((9 / 16 + eta) / 4)) / 2)) *
                Real.exp (-(a2 / 4) * d ^ 2) * (x ^ (5 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) := by
              have : (24 / (a2 / 2) ^ 2) * Real.exp (-(a2 / 4) * d ^ 2) *
                  (√(Real.pi / (a2 / 4)) / 2) =
                  ((24 / (a2 / 2) ^ 2) * (√(Real.pi / (a2 / 4)) / 2)) *
                    Real.exp (-(a2 / 4) * d ^ 2) := by ring
              rw [this, ha2_eq]; ring
          _ ≤ g0 * (24 / ((9 / 16 + eta) / 2) ^ 2) * √Real.pi * Real.exp (-cexp * x) := by
              rw [hx_cancel, mul_one]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hexp_le
                (le_of_lt (Real.exp_pos _)) (by positivity)
      have hX2' : g0 * (24 / ((9 / 16 + eta) / 2) ^ 2) * √Real.pi * Real.exp (-cexp * x) <
          (1 - eta) * ((9 / 16 : ℝ) / (9 / 16 + eta)) ^ (5 / 2 : ℝ) * clap - (clap - eps) := by
        have h := hX2 x hxX2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      have h1m_nn : 0 ≤ (1 / 3 : ℝ) * ((1 - eta) * g0) :=
        mul_nonneg (by norm_num) (mul_nonneg (by linarith) (le_of_lt hg0_pos))
      have hx25_nn : 0 ≤ x ^ (5 / 2 : ℝ) := by positivity
      have hstepA : (1 - eta) * ((9 / 16 : ℝ) / (9 / 16 + eta)) ^ (5 / 2 : ℝ) * clap -
          g0 * (24 / ((9 / 16 + eta) / 2) ^ 2) * √Real.pi * Real.exp (-cexp * x) ≤
          x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) *
            ((1 - eta) * g0 * ∫ y in (0 : ℝ)..d, y ^ 4 * Real.exp (-a2 * y ^ 2))) := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgtail h1m_nn) hx25_nn
        rw [mul_sub, mul_sub, hmain] at h1
        rw [← mul_assoc (1 / 3 : ℝ) ((1 - eta) * g0)]
        exact le_trans (sub_le_sub_left herr_le _) (sub_le_comm.mp h1)
      have hstepB : x ^ (5 / 2 : ℝ) * ((1 / 3 : ℝ) *
            ((1 - eta) * g0 * ∫ y in (0 : ℝ)..d, y ^ 4 * Real.exp (-a2 * y ^ 2))) ≤
          x ^ (5 / 2 : ℝ) * (8 : ℝ) ^ x * masterKernel x := by
        rw [hrepr, hsplit]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith [hhead_ge, htail_nn]) (by norm_num)) hx25_nn
      have hlt : clap - eps < x ^ (5 / 2 : ℝ) * (8 : ℝ) ^ x * masterKernel x :=
        lt_of_lt_of_le (lt_sub_comm.mp hX2') (le_trans hstepA hstepB)
      rw [lt_sub_iff_add_lt, show -eps + clap = clap - eps by ring]
      exact hlt
    · -- Upper bound < clap + eps
      have hX1' : (1 / 3 : ℝ) * x ^ (5 / 2 : ℝ) *
          Real.exp (-((9 / 16 : ℝ) * d ^ 2) * x) < eps / 2 := by
        have h := hX1 x hxX1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      rw [hrepr]
      have hsub := masterKernel_laplace_upper_bound hgY_bound rfl hbY_nn
        (fun y hy => (hgY_near y hy).2) (fun y hy => (hbY_bounds y hy).2)
        hint_all hg0_pos heta_pos hd_pos hd_le12 hx_pos hclap_id hup_eta hX1' hsplit
      linarith
  exact hlaplace

private theorem masterKernel_sandwich_templates :
    (∀ x : ℝ, 1 / 2 < x →
      4 * (7 * x ^ 2 + 17 * x + 7) * (x + 1 / 2) ^ (-(5 / 2 : ℝ)) +
        (2 * x + 2) * (2 * x + 1) * (x + 3 / 2) ^ (-(5 / 2 : ℝ)) <
      16 * x * (2 * x - 1) * (x - 1 / 2) ^ (-(5 / 2 : ℝ))) ∧
    (∀ x : ℝ, 1 / 2 < x →
      16 * x * (2 * x - 1) * x ^ (-(5 / 2 : ℝ)) <
      4 * (7 * x ^ 2 + 17 * x + 7) * (x + 1) ^ (-(5 / 2 : ℝ)) +
        (2 * x + 2) * (2 * x + 1) * (x + 2) ^ (-(5 / 2 : ℝ))) := by
  -- Subsolution a = 3/2 (gives strict upper bound) and supersolution a = 2 (gives strict lower)
  have hrpow_52_sq : ∀ t : ℝ, 0 < t → (t ^ (5 / 2 : ℝ)) ^ 2 = t ^ 5 := by
    intro t ht
    rw [← Real.rpow_natCast (t ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt ht),
      ← Real.rpow_natCast t 5]
    norm_num
  have hsub_32 : ∀ x : ℝ, 1 / 2 < x →
      (2 * x + 2) * (2 * x + 1) * (x + 3 / 2) ^ (-(5 / 2 : ℝ)) +
        4 * (7 * x ^ 2 + 17 * x + 7) * (x - 1 + 3 / 2) ^ (-(5 / 2 : ℝ)) <
      16 * x * (2 * x - 1) * (x - 2 + 3 / 2) ^ (-(5 / 2 : ℝ)) := by
    intro x hx
    let w : ℝ := x - 1 / 2
    have hw : 0 < w := by simp only [w]; linarith
    have hr1 : (w / (w + 1)) ^ (5 / 2 : ℝ) ≤ 8 * w ^ 2 / (8 * w ^ 2 + 20 * w + 15) := by
      have hd : 0 < 8 * w ^ 2 + 20 * w + 15 := by positivity
      have hsq : ((w / (w + 1)) ^ (5 / 2 : ℝ)) ^ 2 ≤
          (8 * w ^ 2 / (8 * w ^ 2 + 20 * w + 15)) ^ 2 := by
        rw [hrpow_52_sq _ (by positivity), div_pow, div_pow,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (8 * w ^ 2) ^ 2 * (w + 1) ^ 5 - w ^ 5 * (8 * w ^ 2 + 20 * w + 15) ^ 2 =
            w ^ 4 * (40 * w ^ 2 + 95 * w + 64) := by ring
        nlinarith [pow_nonneg (le_of_lt hw) 4]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hr2 : (w / (w + 2)) ^ (5 / 2 : ℝ) ≤ 2 * w ^ 2 / (2 * w ^ 2 + 10 * w + 15) := by
      have hsq : ((w / (w + 2)) ^ (5 / 2 : ℝ)) ^ 2 ≤
          (2 * w ^ 2 / (2 * w ^ 2 + 10 * w + 15)) ^ 2 := by
        rw [hrpow_52_sq _ (by positivity), div_pow, div_pow,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (2 * w ^ 2) ^ 2 * (w + 2) ^ 5 - w ^ 5 * (2 * w ^ 2 + 10 * w + 15) ^ 2 =
            w ^ 4 * (20 * w ^ 2 + 95 * w + 128) := by ring
        nlinarith [pow_nonneg (le_of_lt hw) 4]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hpoly : (2 * x + 2) * (2 * x + 1) * (2 * w ^ 2 / (2 * w ^ 2 + 10 * w + 15)) +
        4 * (7 * x ^ 2 + 17 * x + 7) * (8 * w ^ 2 / (8 * w ^ 2 + 20 * w + 15)) <
        16 * x * (2 * x - 1) := by
      have hd1 : 0 < 2 * w ^ 2 + 10 * w + 15 := by positivity
      have hd2 : 0 < 8 * w ^ 2 + 20 * w + 15 := by positivity
      have hx_eq : x = w + 1 / 2 := by simp only [w]; ring
      rw [hx_eq]
      suffices 0 < (16 * (w + 1 / 2) * (2 * (w + 1 / 2) - 1) -
          ((2 * (w + 1 / 2) + 2) * (2 * (w + 1 / 2) + 1) * (2 * w ^ 2 / (2 * w ^ 2 + 10 * w + 15)) +
            4 * (7 * (w + 1 / 2) ^ 2 + 17 * (w + 1 / 2) + 7) *
              (8 * w ^ 2 / (8 * w ^ 2 + 20 * w + 15)))) *
          ((2 * w ^ 2 + 10 * w + 15) * (8 * w ^ 2 + 20 * w + 15)) by
        exact sub_pos.mp (pos_of_mul_pos_left this (by positivity))
      have hid : (16 * (w + 1 / 2) * (2 * (w + 1 / 2) - 1) -
          ((2 * (w + 1 / 2) + 2) * (2 * (w + 1 / 2) + 1) * (2 * w ^ 2 / (2 * w ^ 2 + 10 * w + 15)) +
            4 * (7 * (w + 1 / 2) ^ 2 + 17 * (w + 1 / 2) + 7) *
              (8 * w ^ 2 / (8 * w ^ 2 + 20 * w + 15)))) *
          ((2 * w ^ 2 + 10 * w + 15) * (8 * w ^ 2 + 20 * w + 15)) =
          w * (3600 + 5940 * w + 2420 * w ^ 2 + 360 * w ^ 3) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
      rw [hid]; positivity
    have hrew1 : (x - 1 + 3 / 2) ^ (-(5 / 2 : ℝ)) =
        (w / (w + 1)) ^ (5 / 2 : ℝ) * w ^ (-(5 / 2 : ℝ)) := by
      rw [show x - 1 + 3 / 2 = w + 1 by simp only [w]; ring,
        Real.div_rpow (le_of_lt hw) (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (le_of_lt hw)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hw _)]
    have hrew2 : (x + 3 / 2) ^ (-(5 / 2 : ℝ)) =
        (w / (w + 2)) ^ (5 / 2 : ℝ) * w ^ (-(5 / 2 : ℝ)) := by
      rw [show x + 3 / 2 = w + 2 by simp only [w]; ring,
        Real.div_rpow (le_of_lt hw) (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (le_of_lt hw)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hw _)]
    have hrew0 : x - 2 + 3 / 2 = w := by simp only [w]; ring
    rw [hrew1, hrew2, hrew0]
    have hc1 : 0 < (2 * x + 2) * (2 * x + 1) := by nlinarith
    have hc2 : 0 < 4 * (7 * x ^ 2 + 17 * x + 7) := by positivity
    have hwp : 0 < w ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hw _
    have hsum : (2 * x + 2) * (2 * x + 1) * (w / (w + 2)) ^ (5 / 2 : ℝ) +
        4 * (7 * x ^ 2 + 17 * x + 7) * (w / (w + 1)) ^ (5 / 2 : ℝ) <
        16 * x * (2 * x - 1) :=
      lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hr2 (le_of_lt hc1))
        (mul_le_mul_of_nonneg_left hr1 (le_of_lt hc2))) hpoly
    calc (2 * x + 2) * (2 * x + 1) * ((w / (w + 2)) ^ (5 / 2 : ℝ) * w ^ (-(5 / 2 : ℝ))) +
            4 * (7 * x ^ 2 + 17 * x + 7) * ((w / (w + 1)) ^ (5 / 2 : ℝ) * w ^ (-(5 / 2 : ℝ)))
        = ((2 * x + 2) * (2 * x + 1) * (w / (w + 2)) ^ (5 / 2 : ℝ) +
            4 * (7 * x ^ 2 + 17 * x + 7) * (w / (w + 1)) ^ (5 / 2 : ℝ)) *
            w ^ (-(5 / 2 : ℝ)) := by ring
      _ < 16 * x * (2 * x - 1) * w ^ (-(5 / 2 : ℝ)) := mul_lt_mul_of_pos_right hsum hwp
  have hsup_2 : ∀ x : ℝ, 1 / 2 < x →
      16 * x * (2 * x - 1) * x ^ (-(5 / 2 : ℝ)) <
      (2 * x + 2) * (2 * x + 1) * (x + 2) ^ (-(5 / 2 : ℝ)) +
        4 * (7 * x ^ 2 + 17 * x + 7) * (x + 1) ^ (-(5 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hr1 : 16 * x ^ 3 / (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5) ≤
        (x / (x + 1)) ^ (5 / 2 : ℝ) := by
      have hsq : (16 * x ^ 3 / (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5)) ^ 2 ≤
          ((x / (x + 1)) ^ (5 / 2 : ℝ)) ^ 2 := by
        rw [hrpow_52_sq _ (by positivity), div_pow, div_pow,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : x ^ 5 * (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5) ^ 2 -
            (16 * x ^ 3) ^ 2 * (x + 1) ^ 5 =
            x ^ 5 * (20 * x ^ 2 + 44 * x + 25) := by ring
        nlinarith [pow_nonneg (le_of_lt hx0) 5]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hr2 : 2 * x ^ 3 / (2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5) ≤
        (x / (x + 2)) ^ (5 / 2 : ℝ) := by
      have hsq : (2 * x ^ 3 / (2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5)) ^ 2 ≤
          ((x / (x + 2)) ^ (5 / 2 : ℝ)) ^ 2 := by
        rw [hrpow_52_sq _ (by positivity), div_pow, div_pow,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : x ^ 5 * (2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5) ^ 2 -
            (2 * x ^ 3) ^ 2 * (x + 2) ^ 5 =
            x ^ 5 * (5 * x ^ 2 + 22 * x + 25) := by ring
        nlinarith [pow_nonneg (le_of_lt hx0) 5]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hpoly : 16 * x * (2 * x - 1) <
        (2 * x + 2) * (2 * x + 1) * (2 * x ^ 3 / (2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5)) +
          4 * (7 * x ^ 2 + 17 * x + 7) * (16 * x ^ 3 / (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5)) := by
      have hd1 : 0 < 2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5 := by positivity
      have hd2 : 0 < 16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5 := by positivity
      suffices 0 < (((2 * x + 2) * (2 * x + 1) *
            (2 * x ^ 3 / (2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5)) +
          4 * (7 * x ^ 2 + 17 * x + 7) *
            (16 * x ^ 3 / (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5))) -
          16 * x * (2 * x - 1)) *
          ((2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5) *
            (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5)) by
        exact sub_pos.mp (pos_of_mul_pos_left this (by positivity))
      have hid : (((2 * x + 2) * (2 * x + 1) *
            (2 * x ^ 3 / (2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5)) +
          4 * (7 * x ^ 2 + 17 * x + 7) *
            (16 * x ^ 3 / (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5))) -
          16 * x * (2 * x - 1)) *
          ((2 * x ^ 3 + 10 * x ^ 2 + 15 * x + 5) *
            (16 * x ^ 3 + 40 * x ^ 2 + 30 * x + 5)) =
          x * (400 + 2800 * x + 6260 * x ^ 2 + 5780 * x ^ 3 + 3120 * x ^ 4 + 720 * x ^ 5) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
      rw [hid]; positivity
    have hrew1 : (x + 1) ^ (-(5 / 2 : ℝ)) =
        (x / (x + 1)) ^ (5 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hx0) (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (le_of_lt hx0)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hx0 _)]
    have hrew2 : (x + 2) ^ (-(5 / 2 : ℝ)) =
        (x / (x + 2)) ^ (5 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hx0) (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (le_of_lt hx0)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hx0 _)]
    rw [hrew1, hrew2]
    have hxp : 0 < x ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hsum : 16 * x * (2 * x - 1) <
        (2 * x + 2) * (2 * x + 1) * (x / (x + 2)) ^ (5 / 2 : ℝ) +
          4 * (7 * x ^ 2 + 17 * x + 7) * (x / (x + 1)) ^ (5 / 2 : ℝ) :=
      lt_of_lt_of_le hpoly (add_le_add (mul_le_mul_of_nonneg_left hr2 (by positivity))
        (mul_le_mul_of_nonneg_left hr1 (by positivity)))
    calc 16 * x * (2 * x - 1) * x ^ (-(5 / 2 : ℝ))
        < ((2 * x + 2) * (2 * x + 1) * (x / (x + 2)) ^ (5 / 2 : ℝ) +
            4 * (7 * x ^ 2 + 17 * x + 7) * (x / (x + 1)) ^ (5 / 2 : ℝ)) *
            x ^ (-(5 / 2 : ℝ)) := mul_lt_mul_of_pos_right hsum hxp
      _ = _ := by ring
  refine ⟨fun x hx => ?_, fun x hx => by linarith [hsup_2 x hx]⟩
  have h := hsub_32 x hx
  rw [show x - 1 + 3 / 2 = x + 1 / 2 by ring, show x - 2 + 3 / 2 = x - 1 / 2 by ring] at h
  linarith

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
  let clap : ℝ := √Real.pi / (54 * √3)
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hclap_pos : 0 < clap := by simp only [clap]; positivity
  have hlaplace : Filter.Tendsto
      (fun x : ℝ => x ^ (5 / 2 : ℝ) * (8 : ℝ) ^ x * masterKernel x)
      Filter.atTop (nhds clap) := masterKernel_laplace
  refine ⟨hlaplace, fun z hz => ?_⟩
  have hrec := master_kernel_factorization_and_recurrence.2.2.2.2.2
  have hpos := master_kernel_factorization_and_recurrence.2.1
  let u : ℝ → ℝ := fun t => (8 : ℝ) ^ t * masterKernel t
  have hu_pos : ∀ t : ℝ, -3 / 2 < t → 0 < u t := fun t ht =>
    mul_pos (Real.rpow_pos_of_pos (by norm_num) t) (hpos t ht)
  have hu_rec : ∀ x : ℝ, 1 / 2 < x →
      16 * x * (2 * x - 1) * u (x - 2) =
        4 * (7 * x ^ 2 + 17 * x + 7) * u (x - 1) + (2 * x + 2) * (2 * x + 1) * u x := by
    intro x hx
    have hr := hrec x hx
    have h8x : (8 : ℝ) ^ x = 64 * (8 : ℝ) ^ (x - 2) := by
      rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num), show (2 : ℝ) + (x - 2) = x by ring]
    have h8x1 : (8 : ℝ) ^ (x - 1) = 8 * (8 : ℝ) ^ (x - 2) := by
      rw [show x - 1 = (x - 2) + 1 by ring, Real.rpow_add_one (by norm_num)]; ring
    simp only [u, h8x, h8x1]
    refine sub_eq_zero.mp ?_
    rw [show 16 * x * (2 * x - 1) * ((8 : ℝ) ^ (x - 2) * masterKernel (x - 2)) -
        (4 * (7 * x ^ 2 + 17 * x + 7) * (8 * (8 : ℝ) ^ (x - 2) * masterKernel (x - 1)) +
          (2 * x + 2) * (2 * x + 1) * (64 * (8 : ℝ) ^ (x - 2) * masterKernel x)) =
        -16 * (8 : ℝ) ^ (x - 2) * (4 * (2 * x + 2) * (2 * x + 1) * masterKernel x +
          2 * (7 * x ^ 2 + 17 * x + 7) * masterKernel (x - 1) -
          x * (2 * x - 1) * masterKernel (x - 2)) by ring, hr, mul_zero]
  -- Limit of (z + a + N)^(5/2) * u(z + N) / clap is 1 for any a > 0
  have hq_lim : ∀ a : ℝ, -z < a →
      Filter.Tendsto
        (fun N : ℕ => (z + (N : ℝ) + a) ^ (5 / 2 : ℝ) * u (z + (N : ℝ)) / clap)
        Filter.atTop (nhds 1) := by
    intro a _
    have hadd : Filter.Tendsto (fun N : ℕ => z + (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ z tendsto_natCast_atTop_atTop
    have h1 := (hlaplace.comp hadd).div_const clap
    rw [div_self (ne_of_gt hclap_pos)] at h1
    have hrat : Filter.Tendsto
        (fun N : ℕ => ((z + (N : ℝ) + a) / (z + (N : ℝ))) ^ (5 / 2 : ℝ))
        Filter.atTop (nhds 1) := by
      have hb : Filter.Tendsto (fun N : ℕ => 1 + a / (z + (N : ℝ))) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hadd)
      have hca : ContinuousAt (fun w : ℝ => w ^ (5 / 2 : ℝ)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have hc := hca.tendsto.comp hb
      rw [Function.comp_def, Real.one_rpow] at hc
      refine hc.congr' ?_
      filter_upwards [hadd.eventually_gt_atTop 0] with N hN
      congr 1; field_simp [ne_of_gt hN]
    have hprod := hrat.mul h1
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hadd.eventually_gt_atTop (max 0 (-a))] with N hN
    have hp1 : 0 < z + (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hp2 : 0 < z + (N : ℝ) + a := by linarith [lt_of_le_of_lt (le_max_right _ _) hN]
    simp only [Function.comp_apply, u]
    rw [Real.div_rpow (le_of_lt hp2) (le_of_lt hp1)]
    have hne : (z + (N : ℝ)) ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp1 _)
    field_simp [hne, ne_of_gt hclap_pos]
  obtain ⟨hsub_32, hsup_2⟩ := masterKernel_sandwich_templates
  -- Deduce q_{3/2}(t) < 1 and q_2(t) > 1 for all t > -3/2 by max/min propagation to +infty
  let q32 : ℝ → ℝ := fun t => (t + 3 / 2) ^ (5 / 2 : ℝ) * u t / clap
  let q2 : ℝ → ℝ := fun t => (t + 2) ^ (5 / 2 : ℝ) * u t / clap
  have hstep32 : ∀ t : ℝ, -3 / 2 < t → q32 t < max (q32 (t + 1)) (q32 (t + 2)) := by
    intro t ht
    let x : ℝ := t + 2
    have hx : 1 / 2 < x := by simp only [x]; linarith
    have hur := hu_rec x hx
    have hsr := hsub_32 x hx
    let M : ℝ := max (q32 (t + 1)) (q32 (t + 2))
    have hM_pos : 0 < M := lt_of_lt_of_le (by
      have := hu_pos (t + 1) (by linarith)
      have : 0 < t + 1 + 3 / 2 := by linarith
      simp only [q32]; positivity) (le_max_left _ _)
    have hu1 : u (x - 1) ≤ M * clap * (x - 1 + 3 / 2) ^ (-(5 / 2 : ℝ)) := by
      have hle : q32 (t + 1) ≤ M := le_max_left _ _
      simp only [q32] at hle
      have hp : 0 < (t + 1 + 3 / 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 := (div_le_iff₀ hclap_pos).mp hle
      rw [show x - 1 = t + 1 by simp only [x]; ring, Real.rpow_neg (by linarith),
        ← div_eq_mul_inv, le_div_iff₀ hp]
      linarith
    have hu2 : u x ≤ M * clap * (x + 3 / 2) ^ (-(5 / 2 : ℝ)) := by
      have hle : q32 (t + 2) ≤ M := le_max_right _ _
      simp only [q32] at hle
      have hp : 0 < (t + 2 + 3 / 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 := (div_le_iff₀ hclap_pos).mp hle
      rw [show x = t + 2 by rfl, Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hp]
      linarith
    have hut : 16 * x * (2 * x - 1) * u t <
        16 * x * (2 * x - 1) * (M * clap * (t + 3 / 2) ^ (-(5 / 2 : ℝ))) := by
      rw [show u t = u (x - 2) by congr 1; simp only [x]; ring, hur]
      calc 4 * (7 * x ^ 2 + 17 * x + 7) * u (x - 1) + (2 * x + 2) * (2 * x + 1) * u x
          ≤ 4 * (7 * x ^ 2 + 17 * x + 7) * (M * clap * (x - 1 + 3 / 2) ^ (-(5 / 2 : ℝ))) +
              (2 * x + 2) * (2 * x + 1) * (M * clap * (x + 3 / 2) ^ (-(5 / 2 : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left hu1 (by positivity))
              (mul_le_mul_of_nonneg_left hu2 (by positivity))
        _ = M * clap * ((2 * x + 2) * (2 * x + 1) * (x + 3 / 2) ^ (-(5 / 2 : ℝ)) +
              4 * (7 * x ^ 2 + 17 * x + 7) * (x - 1 + 3 / 2) ^ (-(5 / 2 : ℝ))) := by ring
        _ < M * clap * (16 * x * (2 * x - 1) * (x - 2 + 3 / 2) ^ (-(5 / 2 : ℝ))) := by
            rw [show x - 1 + 3 / 2 = x + 1 / 2 by ring,
              show x - 2 + 3 / 2 = x - 1 / 2 by ring]
            have := mul_lt_mul_of_pos_left hsr (mul_pos hM_pos hclap_pos); linarith
        _ = 16 * x * (2 * x - 1) * (M * clap * (t + 3 / 2) ^ (-(5 / 2 : ℝ))) := by
            rw [show x - 2 + 3 / 2 = t + 3 / 2 by simp only [x]; ring]; ring
    have hc : 0 < 16 * x * (2 * x - 1) := mul_pos (by linarith) (by linarith)
    have hut' : u t < M * clap * (t + 3 / 2) ^ (-(5 / 2 : ℝ)) := lt_of_mul_lt_mul_left hut hc.le
    simp only [q32]
    rw [div_lt_iff₀ hclap_pos]
    have hp : 0 < (t + 3 / 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hmul := mul_lt_mul_of_pos_left hut' hp
    have hcancel : (t + 3 / 2) ^ (5 / 2 : ℝ) * (M * clap * (t + 3 / 2) ^ (-(5 / 2 : ℝ))) =
        M * clap := by
      rw [Real.rpow_neg (by linarith), mul_left_comm, mul_inv_cancel₀ (ne_of_gt hp), mul_one]
    linarith
  have hstep2 : ∀ t : ℝ, -3 / 2 < t → min (q2 (t + 1)) (q2 (t + 2)) < q2 t := by
    intro t ht
    let x : ℝ := t + 2
    have hx : 1 / 2 < x := by simp only [x]; linarith
    have hur := hu_rec x hx
    have hsr := hsup_2 x hx
    let m : ℝ := min (q2 (t + 1)) (q2 (t + 2))
    have hm_pos : 0 < m := lt_min
      (by have := hu_pos (t + 1) (by linarith); have : 0 < t + 3 := by linarith
          simp only [q2, show t + 1 + 2 = t + 3 by ring]; positivity)
      (by have := hu_pos (t + 2) (by linarith); have : 0 < t + 4 := by linarith
          simp only [q2, show t + 2 + 2 = t + 4 by ring]; positivity)
    have hu1 : m * clap * (x + 1) ^ (-(5 / 2 : ℝ)) ≤ u (x - 1) := by
      have hle : m ≤ q2 (t + 1) := min_le_left _ _
      simp only [q2] at hle
      have hp : 0 < (t + 1 + 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 := (le_div_iff₀ hclap_pos).mp hle
      rw [show x - 1 = t + 1 by simp only [x]; ring,
        show x + 1 = t + 1 + 2 by simp only [x]; ring,
        Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_iff₀ hp]
      linarith
    have hu2 : m * clap * (x + 2) ^ (-(5 / 2 : ℝ)) ≤ u x := by
      have hle : m ≤ q2 (t + 2) := min_le_right _ _
      simp only [q2] at hle
      have hp : 0 < (t + 2 + 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 := (le_div_iff₀ hclap_pos).mp hle
      rw [show x = t + 2 by rfl, Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_iff₀ hp]
      linarith
    have hut : 16 * x * (2 * x - 1) * (m * clap * x ^ (-(5 / 2 : ℝ))) <
        16 * x * (2 * x - 1) * u t := by
      rw [show u t = u (x - 2) by congr 1; simp only [x]; ring, hur]
      calc 16 * x * (2 * x - 1) * (m * clap * x ^ (-(5 / 2 : ℝ)))
          = m * clap * (16 * x * (2 * x - 1) * x ^ (-(5 / 2 : ℝ))) := by ring
        _ < m * clap * ((2 * x + 2) * (2 * x + 1) * (x + 2) ^ (-(5 / 2 : ℝ)) +
              4 * (7 * x ^ 2 + 17 * x + 7) * (x + 1) ^ (-(5 / 2 : ℝ))) :=
            by have := mul_lt_mul_of_pos_left hsr (mul_pos hm_pos hclap_pos); linarith
        _ = 4 * (7 * x ^ 2 + 17 * x + 7) * (m * clap * (x + 1) ^ (-(5 / 2 : ℝ))) +
              (2 * x + 2) * (2 * x + 1) * (m * clap * (x + 2) ^ (-(5 / 2 : ℝ))) := by ring
        _ ≤ 4 * (7 * x ^ 2 + 17 * x + 7) * u (x - 1) + (2 * x + 2) * (2 * x + 1) * u x :=
            add_le_add (mul_le_mul_of_nonneg_left hu1 (by positivity))
              (mul_le_mul_of_nonneg_left hu2 (by positivity))
    have hc : 0 < 16 * x * (2 * x - 1) := mul_pos (by linarith) (by linarith)
    have hut' : m * clap * (t + 2) ^ (-(5 / 2 : ℝ)) < u t := lt_of_mul_lt_mul_left hut hc.le
    simp only [q2]
    rw [lt_div_iff₀ hclap_pos]
    have hp : 0 < (t + 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hmul := mul_lt_mul_of_pos_left hut' hp
    have hcancel : (t + 2) ^ (5 / 2 : ℝ) * (m * clap * (t + 2) ^ (-(5 / 2 : ℝ))) = m * clap := by
      rw [Real.rpow_neg (by linarith), mul_left_comm, mul_inv_cancel₀ (ne_of_gt hp), mul_one]
    linarith
  have hind32 : ∀ (t : ℝ), -3 / 2 < t → ∀ N : ℕ,
      q32 t < max (q32 (t + ((N + 1 : ℕ) : ℝ))) (q32 (t + ((N + 2 : ℕ) : ℝ))) := by
    intro t ht N
    induction N with
    | zero => simpa using hstep32 t ht
    | succ k ih =>
      have hk := hstep32 (t + ((k + 1 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
      rw [show t + ((k + 1 : ℕ) : ℝ) + 1 = t + ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        show t + ((k + 1 : ℕ) : ℝ) + 2 = t + ((k + 3 : ℕ) : ℝ) by push_cast; ring] at hk
      exact lt_of_lt_of_le ih (max_le (le_of_lt hk) (le_max_left _ _))
  have hind2 : ∀ (t : ℝ), -3 / 2 < t → ∀ N : ℕ,
      min (q2 (t + ((N + 1 : ℕ) : ℝ))) (q2 (t + ((N + 2 : ℕ) : ℝ))) < q2 t := by
    intro t ht N
    induction N with
    | zero => simpa using hstep2 t ht
    | succ k ih =>
      have hk := hstep2 (t + ((k + 1 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
      rw [show t + ((k + 1 : ℕ) : ℝ) + 1 = t + ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        show t + ((k + 1 : ℕ) : ℝ) + 2 = t + ((k + 3 : ℕ) : ℝ) by push_cast; ring] at hk
      exact lt_of_le_of_lt (le_min (le_of_lt hk) (min_le_left _ _)) ih
  have hq32_le : ∀ t : ℝ, -3 / 2 < t → q32 t ≤ 1 := by
    intro t ht
    have hl : Filter.Tendsto (fun N : ℕ => q32 (t + (N : ℝ))) Filter.atTop (nhds 1) := by
      -- Same limit for arbitrary t > -3/2
      have hadd : Filter.Tendsto (fun N : ℕ => t + (N : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ t tendsto_natCast_atTop_atTop
      have h1 := (hlaplace.comp hadd).div_const clap
      rw [div_self (ne_of_gt hclap_pos)] at h1
      have hb : Filter.Tendsto (fun N : ℕ => 1 + (3 / 2 : ℝ) / (t + (N : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hadd)
      have hca : ContinuousAt (fun w : ℝ => w ^ (5 / 2 : ℝ)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have hrat := (hca.tendsto.comp hb).mul h1
      rw [Real.one_rpow, mul_one] at hrat
      refine hrat.congr' ?_
      filter_upwards [hadd.eventually_gt_atTop 0] with N (hN : 0 < t + (N : ℝ))
      simp only [Function.comp_apply, q32, u]
      have hrew : 1 + (3 / 2 : ℝ) / (t + (N : ℝ)) = (t + (N : ℝ) + 3 / 2) / (t + (N : ℝ)) := by
        field_simp [ne_of_gt hN]
      rw [hrew, Real.div_rpow (by linarith) (le_of_lt hN)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hN _), ne_of_gt hclap_pos]
    have hmax_lim : Filter.Tendsto
        (fun N : ℕ => max (q32 (t + ((N + 1 : ℕ) : ℝ))) (q32 (t + ((N + 2 : ℕ) : ℝ))))
        Filter.atTop (nhds (max 1 1)) :=
      (hl.comp (Filter.tendsto_add_atTop_nat 1)).max (hl.comp (Filter.tendsto_add_atTop_nat 2))
    rw [max_self] at hmax_lim
    exact ge_of_tendsto hmax_lim (Filter.Eventually.of_forall fun N => le_of_lt (hind32 t ht N))
  have hq2_ge : ∀ t : ℝ, -3 / 2 < t → 1 ≤ q2 t := by
    intro t ht
    have hl : Filter.Tendsto (fun N : ℕ => q2 (t + (N : ℝ))) Filter.atTop (nhds 1) := by
      have hadd : Filter.Tendsto (fun N : ℕ => t + (N : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ t tendsto_natCast_atTop_atTop
      have h1 := (hlaplace.comp hadd).div_const clap
      rw [div_self (ne_of_gt hclap_pos)] at h1
      have hb : Filter.Tendsto (fun N : ℕ => 1 + (2 : ℝ) / (t + (N : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hadd)
      have hca : ContinuousAt (fun w : ℝ => w ^ (5 / 2 : ℝ)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have hrat := (hca.tendsto.comp hb).mul h1
      rw [Real.one_rpow, mul_one] at hrat
      refine hrat.congr' ?_
      filter_upwards [hadd.eventually_gt_atTop 0] with N (hN : 0 < t + (N : ℝ))
      simp only [Function.comp_apply, q2, u]
      have hrew : 1 + (2 : ℝ) / (t + (N : ℝ)) = (t + (N : ℝ) + 2) / (t + (N : ℝ)) := by
        field_simp [ne_of_gt hN]
      rw [hrew, Real.div_rpow (by linarith) (le_of_lt hN)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hN _), ne_of_gt hclap_pos]
    have hmin_lim : Filter.Tendsto
        (fun N : ℕ => min (q2 (t + ((N + 1 : ℕ) : ℝ))) (q2 (t + ((N + 2 : ℕ) : ℝ))))
        Filter.atTop (nhds (min 1 1)) :=
      (hl.comp (Filter.tendsto_add_atTop_nat 1)).min (hl.comp (Filter.tendsto_add_atTop_nat 2))
    rw [min_self] at hmin_lim
    exact le_of_tendsto hmin_lim (Filter.Eventually.of_forall fun N => le_of_lt (hind2 t ht N))
  have hlt1 : q32 z < 1 := lt_of_lt_of_le (hstep32 z hz)
    (max_le (hq32_le (z + 1) (by linarith)) (hq32_le (z + 2) (by linarith)))
  have hgt1 : 1 < q2 z := lt_of_le_of_lt
    (le_min (hq2_ge (z + 1) (by linarith)) (hq2_ge (z + 2) (by linarith))) (hstep2 z hz)
  constructor
  · simp only [q2, u] at hgt1
    have h1 := (lt_div_iff₀ hclap_pos).mp hgt1
    have hp : 0 < (z + 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h8 : 0 < (8 : ℝ) ^ z := Real.rpow_pos_of_pos (by norm_num) z
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
    rw [show clap * ((z + 2) ^ (5 / 2 : ℝ))⁻¹ * ((8 : ℝ) ^ z)⁻¹ =
      clap / ((z + 2) ^ (5 / 2 : ℝ) * (8 : ℝ) ^ z) by field_simp, div_lt_iff₀ (mul_pos hp h8)]
    linarith
  · simp only [q32, u] at hlt1
    have h1 := (div_lt_iff₀ hclap_pos).mp hlt1
    have hp : 0 < (z + 3 / 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h8 : 0 < (8 : ℝ) ^ z := Real.rpow_pos_of_pos (by norm_num) z
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num),
      show clap * ((z + 3 / 2) ^ (5 / 2 : ℝ))⁻¹ * ((8 : ℝ) ^ z)⁻¹ =
        clap / ((z + 3 / 2) ^ (5 / 2 : ℝ) * (8 : ℝ) ^ z) by field_simp,
      lt_div_iff₀ (mul_pos hp h8)]
    linarith

private theorem alternating_sum_ratio_tendsto {t r : ℕ → ℝ} {C : ℝ}
    (ht : ∀ n, 0 < t n) (hC : 0 < C)
    (hadd : ∀ n, t (n + 1) + t n = r (n + 1))
    (hr : Filter.Tendsto (fun n : ℕ => r n / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n))
      Filter.atTop (nhds C)) :
    Filter.Tendsto (fun n : ℕ => t n / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n))
      Filter.atTop (nhds ((8 / 9 : ℝ) * C)) := by
  -- K-step alternating telescoping sandwiches t(n) / (n^3 8^n) around (8/9) C
  rw [Metric.tendsto_atTop]
  intro eps heps
  -- Choose M >= 1 such that (2 * C) * (1 / 8)^M < eps / 2
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos heps (by linarith : 0 < 4 * C))
    (by norm_num : (1 / 8 : ℝ) < 1)
  have hstep_r : ∀ j : ℕ,
      Filter.Tendsto
        (fun n : ℕ => r (n - j) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n))
        Filter.atTop (nhds (C * (1 / 8 : ℝ) ^ j)) := by
    intro j
    have hsub : Filter.Tendsto (fun n : ℕ => n - j) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr (fun b =>
        Filter.eventually_atTop.mpr ⟨b + j, fun _ hn => by omega⟩)
    have h1 := hr.comp hsub
    have hrat : Filter.Tendsto
        (fun n : ℕ => (((n - j : ℕ) : ℝ) / (n : ℝ)) ^ 3 * (1 / 8 : ℝ) ^ j)
        Filter.atTop (nhds ((1 / 8 : ℝ) ^ j)) := by
      have hb : Filter.Tendsto (fun n : ℕ => 1 - (j : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (j : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hc := (hb.pow 3).mul_const ((1 / 8 : ℝ) ^ j)
      rw [one_pow, one_mul] at hc
      refine hc.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 1)] with n hn
      congr 2
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega)]; field_simp [hn0]
    refine (h1.mul hrat).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j + 1)] with n hn
    simp only [Function.comp_apply]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnj : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h8 : (8 : ℝ) ^ n = (8 : ℝ) ^ (n - j) * (8 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h8, div_pow, one_div_pow]
    field_simp [hn0, hnj]
  -- Alternating identity: t n = (∑ j ∈ range K, (-1)^j r(n - j)) + (-1)^K t(n - K) for n >= K
  have halt_tel : ∀ K n : ℕ, K ≤ n →
      t n = (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * r (n - j)) + (-1 : ℝ) ^ K * t (n - K) := by
    intro K
    induction K with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      rw [Finset.sum_range_succ, ih n (by omega)]
      have h := hadd (n - k - 1)
      rw [show n - k - 1 + 1 = n - k by omega] at h
      rw [show n - (k + 1) = n - k - 1 by omega]
      have : t (n - k) = r (n - k) - t (n - k - 1) := by linarith
      rw [this, pow_succ]; ring
  let sumLim : ℕ → ℝ := fun K => ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * (C * (1 / 8 : ℝ) ^ j)
  have hsumLim : ∀ K : ℕ, sumLim K = (8 / 9 : ℝ) * C * (1 - (-1 / 8 : ℝ) ^ K) := by
    intro K
    simp only [sumLim]
    have hrew : (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * (C * (1 / 8 : ℝ) ^ j)) =
        C * ∑ j ∈ Finset.range K, (-1 / 8 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show (-1 / 8 : ℝ) = (-1 : ℝ) * (1 / 8 : ℝ) by norm_num, mul_pow]; ring
    rw [hrew, geom_sum_eq (by norm_num : (-1 / 8 : ℝ) ≠ 1)]; ring
  have hsum_tend : ∀ K : ℕ,
      Filter.Tendsto
        (fun n : ℕ => (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * r (n - j)) /
          ((n : ℝ) ^ 3 * (8 : ℝ) ^ n))
        Filter.atTop (nhds (sumLim K)) := by
    intro K
    have h := tendsto_finsetSum (Finset.range K) (fun j _ => (hstep_r j).const_mul ((-1 : ℝ) ^ j))
    exact h.congr (fun n => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring)
  let Ke : ℕ := 2 * (M + 1)
  let Ko : ℕ := 2 * (M + 1) + 1
  obtain ⟨Ne, hNe⟩ := Metric.tendsto_atTop.mp (hsum_tend Ke) (eps / 2) (half_pos heps)
  obtain ⟨No, hNo⟩ := Metric.tendsto_atTop.mp (hsum_tend Ko) (eps / 2) (half_pos heps)
  refine ⟨max (Ko + 1) (max Ne No), fun n hn => ?_⟩
  have hnK : Ko + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnNe : Ne ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnNo : No ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hden : 0 < (n : ℝ) ^ 3 * (8 : ℝ) ^ n := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hge : (∑ j ∈ Finset.range Ke, (-1 : ℝ) ^ j * r (n - j)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) ≤
      t n / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
    rw [halt_tel Ke n (by omega)]
    have : (-1 : ℝ) ^ Ke = 1 := by simp only [Ke]; rw [pow_mul]; norm_num
    rw [this, one_mul]; linarith [ht (n - Ke)]
  have hle : t n / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) ≤
      (∑ j ∈ Finset.range Ko, (-1 : ℝ) ^ j * r (n - j)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
    rw [halt_tel Ko n (by omega)]
    have : (-1 : ℝ) ^ Ko = -1 := by simp only [Ko]; rw [pow_succ, pow_mul]; norm_num
    rw [this]; linarith [ht (n - Ko)]
  have he' := (abs_lt.mp (by simpa [Real.dist_eq] using hNe n hnNe)).1
  have ho' := (abs_lt.mp (by simpa [Real.dist_eq] using hNo n hnNo)).2
  have hpowKe : (-1 / 8 : ℝ) ^ Ke = (1 / 8 : ℝ) ^ Ke := by
    simp only [Ke, show (-1 / 8 : ℝ) = (-1) * (1 / 8) by norm_num, mul_pow, pow_mul]; norm_num
  have hpowKo : (-1 / 8 : ℝ) ^ Ko = -((1 / 8 : ℝ) ^ Ko) := by
    simp only [Ko, show (-1 / 8 : ℝ) = (-1) * (1 / 8) by norm_num, mul_pow]
    rw [pow_succ (-1 : ℝ), pow_mul (-1 : ℝ)]; norm_num
  have hKe_small : (8 / 9 : ℝ) * C * (1 / 8 : ℝ) ^ Ke < eps / 2 := by
    have h1 : (1 / 8 : ℝ) ^ Ke ≤ (1 / 8 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp only [Ke]; omega)
    have h2 : C * (1 / 8 : ℝ) ^ M < eps / 4 := by
      have := mul_lt_mul_of_pos_left hM hC
      have hc : C * (eps / (4 * C)) = eps / 4 := by field_simp [ne_of_gt hC]
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C)
    nlinarith
  have hKo_small : (8 / 9 : ℝ) * C * (1 / 8 : ℝ) ^ Ko < eps / 2 := by
    have h1 : (1 / 8 : ℝ) ^ Ko ≤ (1 / 8 : ℝ) ^ Ke :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp only [Ke, Ko]; omega)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (8 / 9 : ℝ) * C)
    linarith
  rw [hsumLim Ke, hpowKe] at he'
  rw [hsumLim Ko, hpowKo] at ho'
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem rpow_five_halves_sq {z : ℝ} (hz : 0 < z) :
    (z ^ (5 / 2 : ℝ)) ^ 2 = z ^ 5 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hz), ← Real.rpow_natCast z 5]
  congr 1; norm_num

private theorem htA_bounds (hpi3 : 0 < Real.pi - 3) : ∀ n : ℕ, 2 ≤ n →
    let Mabs : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * shiftMinimalSol 0 (m + 1)
    let Q : ℕ → ℝ := convDen (shiftCoeffA 0) (shiftCoeffB 0)
    (15309 / 32 : ℝ) * (2 * (Real.pi - 3) / Real.pi) * (n : ℝ) ^ 3 * (8 : ℝ) ^ n <
      2 * (Q n / Mabs n) ∧
    2 * (Q n / Mabs n) <
      8748 * (2 * (Real.pi - 3) / Real.pi) * (n : ℝ) ^ 3 * (8 : ℝ) ^ n := by
  intro n hn Mabs Q
  obtain ⟨_, hsand⟩ := master_kernel_laplace_and_sandwich
  let clap : ℝ := √Real.pi / (54 * √3)
  have hclap_sq : clap ^ 2 = Real.pi / 8748 := by
    simp only [clap]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos), Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos := master_kernel_factorization_and_recurrence.2.1
  have hrp52 : ∀ z : ℝ, 0 < z → (z ^ (5 / 2 : ℝ)) ^ 2 = z ^ 5 :=
    fun _ hz => rpow_five_halves_sq hz
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  let rfn : ℕ → ℝ := fun k =>
    masterKernel ((0 : ℝ) - 1) /
      ((8 : ℝ) ^ (k + 1) * (2 * (((k + 1 : ℕ) : ℝ) + 0) + 1) *
        (2 * (((k + 1 : ℕ) : ℝ) + 0) + 2) *
        masterKernel (((k + 1 : ℕ) : ℝ) + 0) * masterKernel ((k : ℝ) + 0))
  have ht_pos : ∀ k, 0 < Q k / Mabs k := fun k =>
    div_pos (euler_wallis_identity (fun _ hi => shiftCoeffA_pos (by norm_num) hi)
      (fun _ hi => le_of_lt (shiftCoeffB_pos (by norm_num) hi)) k).1
      (shiftMinimalSol_sign_and_abs (by norm_num) k).1
  have hadd1 : Q (m + 1) / Mabs (m + 1) + Q m / Mabs m = rfn m := shift_tn_add (by norm_num) m
  have hadd0 : Q m / Mabs m + Q (m - 1) / Mabs (m - 1) = rfn (m - 1) := by
    simpa only [Q, Mabs, rfn, show m - 1 + 1 = m by omega] using
      shift_tn_add (s := 0) (by norm_num) (m - 1)
  have hkm1 : masterKernel ((0 : ℝ) - 1) = 2 * (Real.pi - 3) := by
    rw [zero_sub]; exact padeIntegral_zero_and_one.2.2.1
  -- Sandwich on rfn k for any k : Nat
  have hrfn_sand : ∀ k : ℕ,
      let z : ℝ := ((k + 1 : ℕ) : ℝ)
      (2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) * (8 : ℝ) ^ (k + 1) *
          (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1))) < rfn k ∧
      rfn k < (2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) * (8 : ℝ) ^ (k + 1) *
          (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1))) := by
    intro k z
    have hzk : (k : ℝ) = z - 1 := by simp only [z, Nat.cast_add, Nat.cast_one]; ring
    have hz_pos : 0 < z := by simp only [z]; positivity
    obtain ⟨hlo1, hhi1⟩ := hsand z (by linarith)
    obtain ⟨hlo0, hhi0⟩ := hsand (z - 1) (by linarith)
    have hmk1 := hpos z (by linarith)
    have hmk0 := hpos (z - 1) (by linarith)
    have h8z : (8 : ℝ) ^ (-z) * (8 : ℝ) ^ (-(z - 1)) = 8 / ((8 : ℝ) ^ (k + 1)) ^ 2 := by
      rw [← Real.rpow_add (by norm_num), show -z + -(z - 1) = 1 + -(2 * z) by ring,
        Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num),
        show 2 * z = ((2 * (k + 1) : ℕ) : ℝ) by simp only [z]; push_cast; ring,
        Real.rpow_natCast, show 2 * (k + 1) = (k + 1) * 2 by ring, pow_mul, div_eq_mul_inv]
    have hprod_hi : masterKernel z * masterKernel (z - 1) <
        (Real.pi / 8748) * (8 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
          (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ))⁻¹ := by
      calc masterKernel z * masterKernel (z - 1)
          < (clap * (z + 3 / 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-z)) *
              (clap * (z - 1 + 3 / 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-(z - 1))) :=
            mul_lt_mul'' hhi1 hhi0 (le_of_lt hmk1) (le_of_lt hmk0)
        _ = clap ^ 2 * ((8 : ℝ) ^ (-z) * (8 : ℝ) ^ (-(z - 1))) *
              ((z + 3 / 2) ^ (-(5 / 2 : ℝ)) * (z + 1 / 2) ^ (-(5 / 2 : ℝ))) := by
            rw [show z - 1 + 3 / 2 = z + 1 / 2 by ring]; ring
        _ = _ := by
            rw [hclap_sq, h8z, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith),
              ← mul_inv, Real.mul_rpow (by linarith) (by linarith)]
    have hprod_lo : (Real.pi / 8748) * (8 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
          (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ))⁻¹ <
        masterKernel z * masterKernel (z - 1) := by
      calc (Real.pi / 8748) * (8 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
            (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ))⁻¹
          = (clap * (z + 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-z)) *
              (clap * (z - 1 + 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-(z - 1))) := by
            rw [← hclap_sq, ← h8z, show z - 1 + 2 = z + 1 by ring,
              Real.mul_rpow (by linarith) (by linarith), mul_inv,
              ← Real.rpow_neg (by linarith), ← Real.rpow_neg (by linarith)]; ring
        _ < masterKernel z * masterKernel (z - 1) :=
            mul_lt_mul'' hlo1 hlo0
              (le_of_lt (mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos)
                (by positivity)) (Real.rpow_pos_of_pos (by linarith) _))
                (Real.rpow_pos_of_pos (by norm_num) _)))
              (le_of_lt (mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos)
                (by positivity)) (Real.rpow_pos_of_pos (by linarith) _))
                (Real.rpow_pos_of_pos (by norm_num) _)))
    have hrfn_eq : rfn k = 2 * (Real.pi - 3) /
        ((8 : ℝ) ^ (k + 1) * ((2 * z + 2) * (2 * z + 1)) *
          (masterKernel z * masterKernel (z - 1))) := by
      simp only [rfn, hkm1, add_zero, hzk]
      change 2 * (Real.pi - 3) /
        ((8 : ℝ) ^ (k + 1) * (2 * z + 1) * (2 * z + 2) * masterKernel z * masterKernel (z - 1)) = _
      congr 1; ring
    rw [hrfn_eq]
    have h8ne : (8 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hl_pos : 0 < (2 * z + 2) * (2 * z + 1) := by positivity
    have hp1 : 0 < ((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) := by positivity
    have hp2 : 0 < ((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) := by positivity
    constructor
    · calc (2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) * (8 : ℝ) ^ (k + 1) *
            (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1)))
          = 2 * (Real.pi - 3) / ((8 : ℝ) ^ (k + 1) * ((2 * z + 2) * (2 * z + 1)) *
              ((Real.pi / 8748) * (8 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
                (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ))⁻¹)) := by
            field_simp [ne_of_gt Real.pi_pos, h8ne, ne_of_gt hl_pos, ne_of_gt hp1]; ring
        _ < _ := div_lt_div_of_pos_left (by linarith) (by positivity)
            (mul_lt_mul_of_pos_left hprod_hi (by positivity))
    · calc 2 * (Real.pi - 3) / ((8 : ℝ) ^ (k + 1) * ((2 * z + 2) * (2 * z + 1)) *
            (masterKernel z * masterKernel (z - 1)))
          < 2 * (Real.pi - 3) / ((8 : ℝ) ^ (k + 1) * ((2 * z + 2) * (2 * z + 1)) *
              ((Real.pi / 8748) * (8 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
                (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ))⁻¹)) :=
            div_lt_div_of_pos_left (by linarith) (by positivity)
              (mul_lt_mul_of_pos_left hprod_lo (by positivity))
        _ = _ := by
            field_simp [ne_of_gt Real.pi_pos, h8ne, ne_of_gt hl_pos, ne_of_gt hp2]; ring
  let z : ℝ := ((m + 1 : ℕ) : ℝ)
  have hz2 : (2 : ℝ) ≤ z := by dsimp only [z]; exact_mod_cast hn
  have hsm := hrfn_sand m
  have hsm1 := hrfn_sand (m - 1)
  rw [show m - 1 + 1 = m by omega] at hsm1
  have hzm1 : (m : ℝ) = z - 1 := by simp only [z, Nat.cast_add, Nat.cast_one]; ring
  -- Compare upper part of rfn (m-1) with lower part of rfn m:
  have hcmp : ((z + 1) * z) ^ (5 / 2 : ℝ) / ((2 * z) * (2 * z - 1)) ≤
      ((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1)) := by
    have hz0 : 0 < z := by linarith
    have h2z1 : 0 < 2 * z - 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (((z + 1) * z) ^ (5 / 2 : ℝ) * ((2 * z + 2) * (2 * z + 1))) ^ 2 ≤
        (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) * (2 * z * (2 * z - 1))) ^ 2 := by
      rw [mul_pow (((z + 1) * z) ^ (5 / 2 : ℝ)),
        mul_pow (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ)),
        hrp52 ((z + 1) * z) (by positivity),
        hrp52 ((z + 3 / 2) * (z + 1 / 2)) (by positivity)]
      let w : ℝ := z - 2
      have hw : 0 ≤ w := by simp only [w]; linarith
      have hzw : z = w + 2 := by simp only [w]; ring
      rw [hzw]
      have hid : ((w + 2 + 3 / 2) * (w + 2 + 1 / 2)) ^ 5 *
            (2 * (w + 2) * (2 * (w + 2) - 1)) ^ 2 -
          ((w + 2 + 1) * (w + 2)) ^ 5 * ((2 * (w + 2) + 2) * (2 * (w + 2) + 1)) ^ 2 =
          (1 / 1024 : ℝ) * (396788400 + 3207646320 * w + 10427887724 * w ^ 2 +
            19216555376 * w ^ 3 + 23004363136 * w ^ 4 + 19157711936 * w ^ 5 +
            11513193664 * w ^ 6 + 5082306048 * w ^ 7 + 1653884928 * w ^ 8 +
            392873984 * w ^ 9 + 66343936 * w ^ 10 + 7553024 * w ^ 11 +
            520192 * w ^ 12 + 16384 * w ^ 13) := by ring
      have hnn : (0 : ℝ) ≤ (1 / 1024 : ℝ) * (396788400 + 3207646320 * w +
          10427887724 * w ^ 2 + 19216555376 * w ^ 3 + 23004363136 * w ^ 4 +
          19157711936 * w ^ 5 + 11513193664 * w ^ 6 + 5082306048 * w ^ 7 +
          1653884928 * w ^ 8 + 392873984 * w ^ 9 + 66343936 * w ^ 10 +
          7553024 * w ^ 11 + 520192 * w ^ 12 + 16384 * w ^ 13) := by positivity
      linarith
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) ?_ hsq
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 3 / 2) * (z + 1 / 2) by positivity)
      (5 / 2 : ℝ)
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 2) * (z + 1) by positivity)
      (5 / 2 : ℝ)
    positivity
  have hlo_z3 : z ^ 3 / 4 ≤
      ((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1)) := by
    have hz0 : 0 < z := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (4 : ℝ)]
    have hsq : (z ^ 3 * ((2 * z + 2) * (2 * z + 1))) ^ 2 ≤
        (4 * ((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow (z ^ 3), mul_pow 4, hrp52 ((z + 3 / 2) * (z + 1 / 2)) (by positivity),
        show (4 : ℝ) ^ 2 = 16 by norm_num]
      have hid : (16 : ℝ) * ((z + 3 / 2) * (z + 1 / 2)) ^ 5 -
          (z ^ 3) ^ 2 * ((2 * z + 2) * (2 * z + 1)) ^ 2 =
          (1 / 64 : ℝ) * (243 + 3240 * z + 18900 * z ^ 2 + 63360 * z ^ 3 +
            134880 * z ^ 4 + 190208 * z ^ 5 + 179584 * z ^ 6 + 111104 * z ^ 7 +
            41472 * z ^ 8 + 7168 * z ^ 9) := by ring
      linarith [show 0 ≤ (1 / 64 : ℝ) * (243 + 3240 * z + 18900 * z ^ 2 + 63360 * z ^ 3 +
        134880 * z ^ 4 + 190208 * z ^ 5 + 179584 * z ^ 6 + 111104 * z ^ 7 +
        41472 * z ^ 8 + 7168 * z ^ 9) by positivity]
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) ?_ hsq
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 3 / 2) * (z + 1 / 2) by positivity)
      (5 / 2 : ℝ)
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 2) * (z + 1) by positivity)
      (5 / 2 : ℝ)
    positivity
  have hhi_z3 : ((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1)) <
      4 * z ^ 3 := by
    have hz0 : 0 < z := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (z + 2) * (z + 1) ≤ 3 * z ^ 2 := by nlinarith
    have h2 : ((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) ≤ (3 * z ^ 2) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (3 * z ^ 2) ^ (5 / 2 : ℝ) < 16 * z ^ 5 := by
      have hsq : ((3 * z ^ 2) ^ (5 / 2 : ℝ)) ^ 2 < (16 * z ^ 5) ^ 2 := by
        rw [hrp52 _ (by positivity)]
        have : (16 * z ^ 5) ^ 2 - (3 * z ^ 2) ^ 5 = 13 * z ^ 10 := by ring
        have : 0 < z ^ 10 := by positivity
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have h4 : 4 * z ^ 2 < (2 * z + 2) * (2 * z + 1) := by nlinarith
    have h5 : 16 * z ^ 5 < 4 * z ^ 3 * ((2 * z + 2) * (2 * z + 1)) := by
      have := mul_lt_mul_of_pos_left h4 (show 0 < 4 * z ^ 3 by positivity); linarith
    linarith
  have hc_fac : 0 < 2 * (Real.pi - 3) / Real.pi := div_pos (by linarith) Real.pi_pos
  constructor
  · have htn_gt : rfn m - rfn (m - 1) < Q (m + 1) / Mabs (m + 1) := by
      linarith [ht_pos (m - 1)]
    have hrm1_lt : rfn (m - 1) < (1 / 8 : ℝ) * ((2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) *
        (8 : ℝ) ^ (m + 1) *
        (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1)))) := by
      have h2 := hsm1.2
      simp only [hzm1, show z - 1 + 2 = z + 1 by ring, show z - 1 + 1 = z by ring,
        show 2 * (z - 1) + 2 = 2 * z by ring, show 2 * (z - 1) + 1 = 2 * z - 1 by ring] at h2
      refine lt_of_lt_of_le h2 ?_
      rw [pow_succ (8 : ℝ) m]
      have := mul_le_mul_of_nonneg_left hcmp
        (show 0 ≤ (2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) * (8 : ℝ) ^ m by positivity)
      linarith
    have h78 : (7 / 8 : ℝ) * ((2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) *
        (8 : ℝ) ^ (m + 1) * (z ^ 3 / 4)) ≤
        (7 / 8 : ℝ) * ((2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) *
        (8 : ℝ) ^ (m + 1) *
        (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 2) * (2 * z + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo_z3 (by positivity)) (by norm_num)
    linarith [hsm.1]
  · have htn_lt : Q (m + 1) / Mabs (m + 1) < rfn m := by linarith [ht_pos m]
    have hrm_lt : rfn m < (2187 / 2 : ℝ) * (2 * (Real.pi - 3) / Real.pi) *
        (8 : ℝ) ^ (m + 1) * (4 * z ^ 3) :=
      lt_trans hsm.2 (mul_lt_mul_of_pos_left hhi_z3 (by positivity))
    linarith

private theorem htC_bounds (hc_pos : 0 < cohenDenom) : ∀ n : ℕ, 2 ≤ n →
    let Mabs : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * shiftMinimalSol (1 / 2) (m + 1)
    let Q : ℕ → ℝ := convDen (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2))
    (15309 / 8 : ℝ) * (2 * cohenDenom / Real.pi) * (n : ℝ) ^ 3 * (8 : ℝ) ^ n <
      Q n / Mabs n ∧
    Q n / Mabs n <
      69984 * (2 * cohenDenom / Real.pi) * (n : ℝ) ^ 3 * (8 : ℝ) ^ n := by
  intro n hn Mabs Q
  obtain ⟨_, hsand⟩ := master_kernel_laplace_and_sandwich
  let clap : ℝ := √Real.pi / (54 * √3)
  have hclap_sq : clap ^ 2 = Real.pi / 8748 := by
    simp only [clap]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos), Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos := master_kernel_factorization_and_recurrence.2.1
  have hrp52 : ∀ z : ℝ, 0 < z → (z ^ (5 / 2 : ℝ)) ^ 2 = z ^ 5 :=
    fun _ hz => rpow_five_halves_sq hz
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let rfn : ℕ → ℝ := fun k =>
    masterKernel ((1 / 2 : ℝ) - 1) /
      ((8 : ℝ) ^ (k + 1) * (2 * (((k + 1 : ℕ) : ℝ) + 1 / 2) + 1) *
        (2 * (((k + 1 : ℕ) : ℝ) + 1 / 2) + 2) *
        masterKernel (((k + 1 : ℕ) : ℝ) + 1 / 2) * masterKernel ((k : ℝ) + 1 / 2))
  have ht_pos : ∀ k, 0 < Q k / Mabs k := fun k =>
    div_pos (euler_wallis_identity (fun _ hi => shiftCoeffA_pos (by norm_num) hi)
      (fun _ hi => le_of_lt (shiftCoeffB_pos (by norm_num) hi)) k).1
      (shiftMinimalSol_sign_and_abs (by norm_num) k).1
  have hadd1 : Q (m + 1) / Mabs (m + 1) + Q m / Mabs m = rfn m := shift_tn_add (by norm_num) m
  have hadd0 : Q m / Mabs m + Q (m - 1) / Mabs (m - 1) = rfn (m - 1) := by
    simpa only [Q, Mabs, rfn, show m - 1 + 1 = m by omega] using
      shift_tn_add (s := 1 / 2) (by norm_num) (m - 1)
  have hkm12 : masterKernel ((1 / 2 : ℝ) - 1) = 2 * cohenDenom := by
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    exact padeIntegral_half_and_three_halves.2.2.1
  have hrfn_sand : ∀ k : ℕ,
      let z : ℝ := ((k + 1 : ℕ) : ℝ)
      (8748 : ℝ) * (2 * cohenDenom / Real.pi) * (8 : ℝ) ^ (k + 1) *
          (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2))) < rfn k ∧
      rfn k < (8748 : ℝ) * (2 * cohenDenom / Real.pi) * (8 : ℝ) ^ (k + 1) *
          (((z + 5 / 2) * (z + 3 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2))) := by
    intro k z
    have hzk : (k : ℝ) = z - 1 := by simp only [z, Nat.cast_add, Nat.cast_one]; ring
    have hz_pos : 0 < z := by simp only [z]; positivity
    obtain ⟨hlo1, hhi1⟩ := hsand (z + 1 / 2) (by linarith)
    obtain ⟨hlo0, hhi0⟩ := hsand (z - 1 / 2) (by linarith)
    have hmk1 := hpos (z + 1 / 2) (by linarith)
    have hmk0 := hpos (z - 1 / 2) (by linarith)
    have h8z : (8 : ℝ) ^ (-(z + 1 / 2)) * (8 : ℝ) ^ (-(z - 1 / 2)) =
        1 / ((8 : ℝ) ^ (k + 1)) ^ 2 := by
      rw [← Real.rpow_add (by norm_num), show -(z + 1 / 2) + -(z - 1 / 2) = -(2 * z) by ring,
        Real.rpow_neg (by norm_num),
        show 2 * z = ((2 * (k + 1) : ℕ) : ℝ) by simp only [z]; push_cast; ring,
        Real.rpow_natCast, show 2 * (k + 1) = (k + 1) * 2 by ring, pow_mul, one_div]
    have hprod_hi : masterKernel (z + 1 / 2) * masterKernel (z - 1 / 2) <
        (Real.pi / 8748) * (1 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
          (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ))⁻¹ := by
      calc masterKernel (z + 1 / 2) * masterKernel (z - 1 / 2)
          < (clap * (z + 1 / 2 + 3 / 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-(z + 1 / 2))) *
              (clap * (z - 1 / 2 + 3 / 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-(z - 1 / 2))) :=
            mul_lt_mul'' hhi1 hhi0 (le_of_lt hmk1) (le_of_lt hmk0)
        _ = clap ^ 2 * ((8 : ℝ) ^ (-(z + 1 / 2)) * (8 : ℝ) ^ (-(z - 1 / 2))) *
              ((z + 2) ^ (-(5 / 2 : ℝ)) * (z + 1) ^ (-(5 / 2 : ℝ))) := by
            rw [show z + 1 / 2 + 3 / 2 = z + 2 by ring,
              show z - 1 / 2 + 3 / 2 = z + 1 by ring]; ring
        _ = _ := by
            rw [hclap_sq, h8z, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith),
              ← mul_inv, Real.mul_rpow (by linarith) (by linarith)]
    have hprod_lo : (Real.pi / 8748) * (1 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
          (((z + 5 / 2) * (z + 3 / 2)) ^ (5 / 2 : ℝ))⁻¹ <
        masterKernel (z + 1 / 2) * masterKernel (z - 1 / 2) := by
      calc (Real.pi / 8748) * (1 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
            (((z + 5 / 2) * (z + 3 / 2)) ^ (5 / 2 : ℝ))⁻¹
          = (clap * (z + 1 / 2 + 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-(z + 1 / 2))) *
              (clap * (z - 1 / 2 + 2) ^ (-(5 / 2 : ℝ)) * (8 : ℝ) ^ (-(z - 1 / 2))) := by
            rw [← hclap_sq, ← h8z, show z + 1 / 2 + 2 = z + 5 / 2 by ring,
              show z - 1 / 2 + 2 = z + 3 / 2 by ring,
              Real.mul_rpow (by linarith) (by linarith), mul_inv,
              ← Real.rpow_neg (by linarith), ← Real.rpow_neg (by linarith)]; ring
        _ < masterKernel (z + 1 / 2) * masterKernel (z - 1 / 2) :=
            mul_lt_mul'' hlo1 hlo0
              (le_of_lt (mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos)
                (by positivity)) (Real.rpow_pos_of_pos (by linarith) _))
                (Real.rpow_pos_of_pos (by norm_num) _)))
              (le_of_lt (mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos)
                (by positivity)) (Real.rpow_pos_of_pos (by linarith) _))
                (Real.rpow_pos_of_pos (by norm_num) _)))
    have hrfn_eq : rfn k = 2 * cohenDenom /
        ((8 : ℝ) ^ (k + 1) * ((2 * z + 3) * (2 * z + 2)) *
          (masterKernel (z + 1 / 2) * masterKernel (z - 1 / 2))) := by
      simp only [rfn, hkm12, hzk]
      change 2 * cohenDenom /
        ((8 : ℝ) ^ (k + 1) * (2 * (z + 1 / 2) + 1) * (2 * (z + 1 / 2) + 2) *
          masterKernel (z + 1 / 2) * masterKernel (z - 1 + 1 / 2)) = _
      rw [show z - 1 + 1 / 2 = z - 1 / 2 by ring]; congr 1; ring
    rw [hrfn_eq]
    have h8ne : (8 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hl_pos : 0 < (2 * z + 3) * (2 * z + 2) := by positivity
    have hp1 : 0 < ((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) := by positivity
    have hp2 : 0 < ((z + 5 / 2) * (z + 3 / 2)) ^ (5 / 2 : ℝ) := by positivity
    constructor
    · calc (8748 : ℝ) * (2 * cohenDenom / Real.pi) * (8 : ℝ) ^ (k + 1) *
            (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2)))
          = 2 * cohenDenom / ((8 : ℝ) ^ (k + 1) * ((2 * z + 3) * (2 * z + 2)) *
              ((Real.pi / 8748) * (1 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
                (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ))⁻¹)) := by
            field_simp [ne_of_gt Real.pi_pos, h8ne, ne_of_gt hl_pos, ne_of_gt hp1]
        _ < _ := div_lt_div_of_pos_left (by linarith) (by positivity)
            (mul_lt_mul_of_pos_left hprod_hi (by positivity))
    · calc 2 * cohenDenom / ((8 : ℝ) ^ (k + 1) * ((2 * z + 3) * (2 * z + 2)) *
            (masterKernel (z + 1 / 2) * masterKernel (z - 1 / 2)))
          < 2 * cohenDenom / ((8 : ℝ) ^ (k + 1) * ((2 * z + 3) * (2 * z + 2)) *
              ((Real.pi / 8748) * (1 / ((8 : ℝ) ^ (k + 1)) ^ 2) *
                (((z + 5 / 2) * (z + 3 / 2)) ^ (5 / 2 : ℝ))⁻¹)) :=
            div_lt_div_of_pos_left (by linarith) (by positivity)
              (mul_lt_mul_of_pos_left hprod_lo (by positivity))
        _ = _ := by
            field_simp [ne_of_gt Real.pi_pos, h8ne, ne_of_gt hl_pos, ne_of_gt hp2]
  let z : ℝ := ((m + 1 : ℕ) : ℝ)
  have hz2 : (2 : ℝ) ≤ z := by dsimp only [z]; exact_mod_cast hn
  have hsm := hrfn_sand m
  have hsm1 := hrfn_sand (m - 1)
  rw [show m - 1 + 1 = m by omega] at hsm1
  have hzm1 : (m : ℝ) = z - 1 := by simp only [z, Nat.cast_add, Nat.cast_one]; ring
  have hcmp : ((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 1) * (2 * z)) ≤
      ((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2)) := by
    have hz0 : 0 < z := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ) * ((2 * z + 3) * (2 * z + 2))) ^ 2 ≤
        (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) * ((2 * z + 1) * (2 * z))) ^ 2 := by
      rw [mul_pow (((z + 3 / 2) * (z + 1 / 2)) ^ (5 / 2 : ℝ)),
        mul_pow (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ)),
        hrp52 ((z + 3 / 2) * (z + 1 / 2)) (by positivity),
        hrp52 ((z + 2) * (z + 1)) (by positivity)]
      let w : ℝ := z - 2
      have hw : 0 ≤ w := by simp only [w]; linarith
      have hzw : z = w + 2 := by simp only [w]; ring
      rw [hzw]
      have hid : ((w + 2 + 2) * (w + 2 + 1)) ^ 5 * ((2 * (w + 2) + 1) * (2 * (w + 2))) ^ 2 -
          ((w + 2 + 3 / 2) * (w + 2 + 1 / 2)) ^ 5 *
            ((2 * (w + 2) + 3) * (2 * (w + 2) + 2)) ^ 2 =
          (1 / 1024 : ℝ) * (9272999700 + 48370077960 * w + 112681865812 * w ^ 2 +
            156497329552 * w ^ 3 + 145329088448 * w ^ 4 + 95630759744 * w ^ 5 +
            45991177024 * w ^ 6 + 16397965824 * w ^ 7 + 4340720640 * w ^ 8 +
            843485184 * w ^ 9 + 117054464 * w ^ 10 + 10993664 * w ^ 11 +
            626688 * w ^ 12 + 16384 * w ^ 13) := by ring
      have hnn : (0 : ℝ) ≤ (1 / 1024 : ℝ) * (9272999700 + 48370077960 * w +
          112681865812 * w ^ 2 + 156497329552 * w ^ 3 + 145329088448 * w ^ 4 +
          95630759744 * w ^ 5 + 45991177024 * w ^ 6 + 16397965824 * w ^ 7 +
          4340720640 * w ^ 8 + 843485184 * w ^ 9 + 117054464 * w ^ 10 +
          10993664 * w ^ 11 + 626688 * w ^ 12 + 16384 * w ^ 13) := by positivity
      linarith
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) ?_ hsq
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 3 / 2) * (z + 1 / 2) by positivity)
      (5 / 2 : ℝ)
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 2) * (z + 1) by positivity)
      (5 / 2 : ℝ)
    positivity
  have hlo_z3 : z ^ 3 / 4 ≤ ((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2)) := by
    have hz0 : 0 < z := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (4 : ℝ)]
    have hsq : (z ^ 3 * ((2 * z + 3) * (2 * z + 2))) ^ 2 ≤
        (4 * ((z + 2) * (z + 1)) ^ (5 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow (z ^ 3), mul_pow 4, hrp52 ((z + 2) * (z + 1)) (by positivity),
        show (4 : ℝ) ^ 2 = 16 by norm_num]
      have hid : (16 : ℝ) * ((z + 2) * (z + 1)) ^ 5 -
          (z ^ 3) ^ 2 * ((2 * z + 3) * (2 * z + 2)) ^ 2 =
          512 + 3840 * z + 12800 * z ^ 2 + 24960 * z ^ 3 + 31520 * z ^ 4 +
            26928 * z ^ 5 + 15724 * z ^ 6 + 6120 * z ^ 7 + 1452 * z ^ 8 + 160 * z ^ 9 := by ring
      linarith [show (0 : ℝ) ≤ 512 + 3840 * z + 12800 * z ^ 2 + 24960 * z ^ 3 + 31520 * z ^ 4 +
        26928 * z ^ 5 + 15724 * z ^ 6 + 6120 * z ^ 7 + 1452 * z ^ 8 + 160 * z ^ 9 by positivity]
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) ?_ hsq
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 3 / 2) * (z + 1 / 2) by positivity)
      (5 / 2 : ℝ)
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (z + 2) * (z + 1) by positivity)
      (5 / 2 : ℝ)
    positivity
  have hhi_z3 : ((z + 5 / 2) * (z + 3 / 2)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2)) <
      8 * z ^ 3 := by
    have hz0 : 0 < z := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (z + 5 / 2) * (z + 3 / 2) ≤ 4 * z ^ 2 := by nlinarith
    have h2 : ((z + 5 / 2) * (z + 3 / 2)) ^ (5 / 2 : ℝ) ≤ (4 * z ^ 2) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (4 * z ^ 2) ^ (5 / 2 : ℝ) = 32 * z ^ 5 := by
      have hsq : ((4 * z ^ 2) ^ (5 / 2 : ℝ)) ^ 2 = (32 * z ^ 5) ^ 2 := by
        rw [hrp52 _ (by positivity)]; ring
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have h4 : 4 * z ^ 2 < (2 * z + 3) * (2 * z + 2) := by nlinarith
    have h5 : 32 * z ^ 5 < 8 * z ^ 3 * ((2 * z + 3) * (2 * z + 2)) := by
      have := mul_lt_mul_of_pos_left h4 (show 0 < 8 * z ^ 3 by positivity); linarith
    linarith
  have hc_fac : 0 < 2 * cohenDenom / Real.pi := div_pos (by linarith) Real.pi_pos
  constructor
  · have htn_gt : rfn m - rfn (m - 1) < Q (m + 1) / Mabs (m + 1) := by
      linarith [ht_pos (m - 1)]
    have hrm1_lt : rfn (m - 1) < (1 / 8 : ℝ) * ((8748 : ℝ) * (2 * cohenDenom / Real.pi) *
        (8 : ℝ) ^ (m + 1) * (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2)))) := by
      have h2 := hsm1.2
      simp only [hzm1, show z - 1 + 5 / 2 = z + 3 / 2 by ring,
        show z - 1 + 3 / 2 = z + 1 / 2 by ring, show 2 * (z - 1) + 3 = 2 * z + 1 by ring,
        show 2 * (z - 1) + 2 = 2 * z by ring] at h2
      refine lt_of_lt_of_le h2 ?_
      rw [pow_succ (8 : ℝ) m]
      have := mul_le_mul_of_nonneg_left hcmp
        (show 0 ≤ (8748 : ℝ) * (2 * cohenDenom / Real.pi) * (8 : ℝ) ^ m by positivity)
      linarith
    have h78 : (7 / 8 : ℝ) * ((8748 : ℝ) * (2 * cohenDenom / Real.pi) *
        (8 : ℝ) ^ (m + 1) * (z ^ 3 / 4)) ≤
        (7 / 8 : ℝ) * ((8748 : ℝ) * (2 * cohenDenom / Real.pi) *
        (8 : ℝ) ^ (m + 1) *
        (((z + 2) * (z + 1)) ^ (5 / 2 : ℝ) / ((2 * z + 3) * (2 * z + 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo_z3 (by positivity)) (by norm_num)
    linarith [hsm.1]
  · have htn_lt : Q (m + 1) / Mabs (m + 1) < rfn m := by linarith [ht_pos m]
    have hrm_lt : rfn m < (8748 : ℝ) * (2 * cohenDenom / Real.pi) *
        (8 : ℝ) ^ (m + 1) * (8 * z ^ 3) :=
      lt_trans hsm.2 (mul_lt_mul_of_pos_left hhi_z3 (by positivity))
    linarith

private theorem universal_shifted_rate : ∀ s : ℝ, -1 / 2 < s →
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
        (continuumValue s - evalCF (shiftCoeffA s) (shiftCoeffB s) n))
      Filter.atTop
      (nhds (2 * Real.pi / (243 * (8 : ℝ) ^ (2 * s) * masterKernel (s - 1) ^ 2))) := by
  intro s hs
  obtain ⟨hlap, _⟩ := master_kernel_laplace_and_sandwich
  let clap : ℝ := √Real.pi / (54 * √3)
  have hclap_sq : clap ^ 2 = Real.pi / 8748 := by
    simp only [clap]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos), Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos := master_kernel_factorization_and_recurrence.2.1
  have ha : ∀ i, 1 ≤ i → 0 < shiftCoeffA s i := fun _ hi => shiftCoeffA_pos hs hi
  have hb : ∀ i, 1 ≤ i → 0 ≤ shiftCoeffB s i := fun _ hi => le_of_lt (shiftCoeffB_pos hs hi)
  let Mabs : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * shiftMinimalSol s (m + 1)
  let Q : ℕ → ℝ := convDen (shiftCoeffA s) (shiftCoeffB s)
  let t : ℕ → ℝ := fun m => Q m / Mabs m
  let r : ℕ → ℝ := fun m =>
    if m = 0 then 0
    else masterKernel (s - 1) /
      ((8 : ℝ) ^ m * (2 * ((m : ℝ) + s) + 1) * (2 * ((m : ℝ) + s) + 2) *
        masterKernel ((m : ℝ) + s) * masterKernel (((m - 1 : ℕ) : ℝ) + s))
  have ht_pos : ∀ m, 0 < t m := fun m =>
    div_pos (euler_wallis_identity ha hb m).1 (shiftMinimalSol_sign_and_abs hs m).1
  have hadd : ∀ m, t (m + 1) + t m = r (m + 1) := by
    intro m; simp only [t, r, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact shift_tn_add hs m
  -- Laplace on m + s and m - 1 + s:
  have hmk_shift : ∀ c : ℝ,
      Filter.Tendsto
        (fun m : ℕ => (m : ℝ) ^ (5 / 2 : ℝ) * (8 : ℝ) ^ m * masterKernel ((m : ℝ) + c))
        Filter.atTop (nhds (clap * (8 : ℝ) ^ (-c))) := by
    intro c
    have hgo : Filter.Tendsto (fun m : ℕ => (m : ℝ) + c) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop
    have h1 := hlap.comp hgo
    have hb1 : Filter.Tendsto (fun m : ℕ => (1 + c / (m : ℝ)) ^ (-(5 / 2 : ℝ)))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun m : ℕ => 1 + c / (m : ℝ)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hc1 : ContinuousAt (fun t : ℝ => t ^ (-(5 / 2 : ℝ))) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have hcomp := hc1.tendsto.comp h0
      rw [Real.one_rpow] at hcomp
      exact hcomp
    have hprod := (h1.mul hb1).mul_const ((8 : ℝ) ^ (-c))
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hgo.eventually_gt_atTop 0] with m hm hmc
    simp only [Function.comp_apply]
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat : 1 + c / (m : ℝ) = ((m : ℝ) + c) / (m : ℝ) := by field_simp [ne_of_gt hm0]
    rw [hrat, Real.rpow_neg (by positivity), Real.div_rpow (le_of_lt hmc) (le_of_lt hm0),
      Real.rpow_add (by norm_num : (0 : ℝ) < 8), Real.rpow_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
    have hne1 : ((m : ℝ) + c) ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hmc _)
    have hne2 : (m : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hm0 _)
    have hne3 : (8 : ℝ) ^ c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) c)
    field_simp [hne1, hne2, hne3]
  let Cr : ℝ := 2187 * (8 : ℝ) ^ (2 * s) * masterKernel (s - 1) / (8 * Real.pi)
  have hmk_sm1 : 0 < masterKernel (s - 1) := hpos (s - 1) (by linarith)
  have hCr_pos : 0 < Cr := by
    simp only [Cr]; have := Real.pi_pos; positivity
  have hr_lim : Filter.Tendsto (fun m : ℕ => r m / ((m : ℝ) ^ 3 * (8 : ℝ) ^ m))
      Filter.atTop (nhds Cr) := by
    have hl1 := hmk_shift s
    have hl2 := hmk_shift (s - 1)
    have hpoly : Filter.Tendsto
        (fun m : ℕ => (2 * ((m : ℝ) + s) + 1) * (2 * ((m : ℝ) + s) + 2) / (m : ℝ) ^ 2)
        Filter.atTop (nhds 4) := by
      have hf : ∀ d : ℝ, Filter.Tendsto (fun m : ℕ => 2 + d / (m : ℝ)) Filter.atTop (nhds 2) :=
        fun d => by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hp := (hf (2 * s + 1)).mul (hf (2 * s + 2))
      rw [show (2 : ℝ) * 2 = 4 by norm_num] at hp
      refine hp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0]; ring
    have hden_lim := (hpoly.mul hl1).mul hl2
    have hden_val : 4 * (clap * (8 : ℝ) ^ (-s)) * (clap * (8 : ℝ) ^ (-(s - 1))) =
        8 * Real.pi / (2187 * (8 : ℝ) ^ (2 * s)) := by
      have h8 : (8 : ℝ) ^ (-s) * (8 : ℝ) ^ (-(s - 1)) = 8 * ((8 : ℝ) ^ (2 * s))⁻¹ := by
        rw [← Real.rpow_add (by norm_num), show -s + -(s - 1) = 1 + -(2 * s) by ring,
          Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
      calc 4 * (clap * (8 : ℝ) ^ (-s)) * (clap * (8 : ℝ) ^ (-(s - 1)))
          = 4 * clap ^ 2 * ((8 : ℝ) ^ (-s) * (8 : ℝ) ^ (-(s - 1))) := by ring
        _ = 8 * Real.pi / (2187 * (8 : ℝ) ^ (2 * s)) := by
            rw [hclap_sq, h8]
            have h8p : (8 : ℝ) ^ (2 * s) ≠ 0 :=
              ne_of_gt (Real.rpow_pos_of_pos (by norm_num) (2 * s))
            field_simp [h8p]; ring
    rw [hden_val] at hden_lim
    have hq := tendsto_const_nhds (x := masterKernel (s - 1)).div hden_lim
      (ne_of_gt (by have := Real.pi_pos; positivity))
    have hqv : masterKernel (s - 1) / (8 * Real.pi / (2187 * (8 : ℝ) ^ (2 * s))) = Cr := by
      simp only [Cr]; field_simp [ne_of_gt Real.pi_pos]
    rw [hqv] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_ne : m ≠ 0 := by omega
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [r, hm_ne, ↓reduceIte]
    rw [Nat.cast_sub hm, Nat.cast_one, show (m : ℝ) - 1 + s = (m : ℝ) + (s - 1) by ring]
    have hm5 : (m : ℝ) ^ (5 / 2 : ℝ) * (m : ℝ) ^ (5 / 2 : ℝ) = (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
      rw [← Real.rpow_add hm0, show (5 / 2 : ℝ) + 5 / 2 = (5 : ℕ) by norm_num,
        Real.rpow_natCast]; ring
    have h8m : (8 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hm2 : (m : ℝ) ^ 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) ^ 3 ≠ 0 := by positivity
    have hmk1 : masterKernel ((m : ℝ) + s) ≠ 0 :=
      ne_of_gt (hpos _ (by linarith))
    have hmk2 : masterKernel ((m : ℝ) + (s - 1)) ≠ 0 :=
      ne_of_gt (hpos _ (by linarith))
    have hl : (2 * ((m : ℝ) + s) + 1) * (2 * ((m : ℝ) + s) + 2) ≠ 0 :=
      ne_of_gt (mul_pos (by linarith) (by linarith))
    dsimp only [Pi.div_apply]
    rw [div_div]
    congr 1
    have hkey : ((2 * ((m : ℝ) + s) + 1) * (2 * ((m : ℝ) + s) + 2) / (m : ℝ) ^ 2) *
          ((m : ℝ) ^ (5 / 2 : ℝ) * (8 : ℝ) ^ m * masterKernel ((m : ℝ) + s)) *
          ((m : ℝ) ^ (5 / 2 : ℝ) * (8 : ℝ) ^ m * masterKernel ((m : ℝ) + (s - 1))) =
        (8 : ℝ) ^ m * (2 * ((m : ℝ) + s) + 1) * (2 * ((m : ℝ) + s) + 2) *
          masterKernel ((m : ℝ) + s) * masterKernel ((m : ℝ) + (s - 1)) *
          ((m : ℝ) ^ 3 * (8 : ℝ) ^ m) := by
      have h1 : (m : ℝ) ^ (5 / 2 : ℝ) * (m : ℝ) ^ (5 / 2 : ℝ) = (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
        rw [hm5]
      calc ((2 * ((m : ℝ) + s) + 1) * (2 * ((m : ℝ) + s) + 2) / (m : ℝ) ^ 2) *
            ((m : ℝ) ^ (5 / 2 : ℝ) * (8 : ℝ) ^ m * masterKernel ((m : ℝ) + s)) *
            ((m : ℝ) ^ (5 / 2 : ℝ) * (8 : ℝ) ^ m * masterKernel ((m : ℝ) + (s - 1)))
          = ((2 * ((m : ℝ) + s) + 1) * (2 * ((m : ℝ) + s) + 2) / (m : ℝ) ^ 2) *
            ((m : ℝ) ^ (5 / 2 : ℝ) * (m : ℝ) ^ (5 / 2 : ℝ)) *
            ((8 : ℝ) ^ m * masterKernel ((m : ℝ) + s)) *
            ((8 : ℝ) ^ m * masterKernel ((m : ℝ) + (s - 1))) := by ring
        _ = _ := by rw [h1]; field_simp [hm2]
    exact hkey
  have ht_lim := alternating_sum_ratio_tendsto ht_pos hCr_pos hadd hr_lim
  have hfin := tendsto_const_nhds (x := 2 / masterKernel (s - 1)).div ht_lim
    (ne_of_gt (by positivity))
  have hval : (2 / masterKernel (s - 1)) / ((8 / 9 : ℝ) * Cr) =
      2 * Real.pi / (243 * (8 : ℝ) ^ (2 * s) * masterKernel (s - 1) ^ 2) := by
    simp only [Cr]
    have h8p : (8 : ℝ) ^ (2 * s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) (2 * s))
    field_simp [ne_of_gt hmk_sm1, ne_of_gt Real.pi_pos, h8p]
    ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [mul_assoc ((n : ℝ) ^ 3 * (8 : ℝ) ^ n), shift_error_formula hs n]
  simp only [t, Q, Mabs]
  have hqn := ne_of_gt (euler_wallis_identity ha hb n).1
  have hmn := ne_of_gt (shiftMinimalSol_sign_and_abs hs n).1
  have hn3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
  have h8n : (8 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  dsimp only [Pi.div_apply]
  field_simp [ne_of_gt hmk_sm1, hqn, hmn, hn3, h8n]

private theorem effective_bounds_cohen
    (haC : ∀ i : ℕ, 1 ≤ i → 0 < cohenCoeffA i)
    (hbC : ∀ i : ℕ, 1 ≤ i → 0 ≤ cohenCoeffB i)
    (hc_pos : 0 < cohenDenom)
    (hc_lo : (193 / 13605 : ℝ) < cohenDenom)
    (hc_hi : cohenDenom < 75189 / 5295465)
    (hcfC1_num : convNum cohenCoeffA cohenCoeffB 1 = 13605)
    (hcfC1_den : convDen cohenCoeffA cohenCoeffB 1 = 193)
    (hinv_lo : (13605 / 193 : ℝ) - 1 / cohenDenom < 17 / 8)
    (hinv_hi : (2 / 40 : ℝ) < (13605 / 193 : ℝ) - 1 / cohenDenom)
    (hpi_lo : (688 / 219 : ℝ) < Real.pi)
    (hpi_hi : Real.pi < 22 / 7) :
    ∀ n : ℕ, 1 ≤ n →
      2 / (5 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) < |evalCF cohenCoeffA cohenCoeffB n - 1 / cohenDenom| ∧
      |evalCF cohenCoeffA cohenCoeffB n - 1 / cohenDenom| <
        17 / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    rw [(euler_wallis_identity haC hbC 1).2.1, hcfC1_num, hcfC1_den, Nat.cast_one,
      one_pow, pow_one, abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨htlo, hthi⟩ := htC_bounds hc_pos n hn2
    have haH : ∀ i, 1 ≤ i → 0 < shiftCoeffA (1 / 2) i :=
      fun _ hi => shiftCoeffA_pos (by norm_num) hi
    have hbH : ∀ i, 1 ≤ i → 0 ≤ shiftCoeffB (1 / 2) i :=
      fun _ hi => le_of_lt (shiftCoeffB_pos (by norm_num) hi)
    have herr : |evalCF cohenCoeffA cohenCoeffB n - 1 / cohenDenom| =
        4 / (cohenDenom * (convDen (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n /
          ((-1 : ℝ) ^ n * shiftMinimalSol (1 / 2) (n + 1)))) := by
      have hsc : evalCF cohenCoeffA cohenCoeffB n - 1 / cohenDenom =
          4 * (evalCF (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n -
            continuumValue (1 / 2)) := by
        rw [continuumValue_half, (euler_wallis_identity haC hbC n).2.1,
          (euler_wallis_identity haH hbH n).2.1]
        obtain ⟨hp, hq⟩ := cohen_conv_scaling n
        simp only [convNum, convDen, hp, hq]
        have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        have hqn := ne_of_gt (convDenAux_pos haH hbH n)
        rw [pow_succ]; field_simp [ne_of_gt hc_pos, h4, hqn]
      have hf := shift_error_formula (s := 1 / 2) (by norm_num) n
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
        padeIntegral_half_and_three_halves.2.2.1] at hf
      have hpr : 0 < 2 * ((-1 : ℝ) ^ n * shiftMinimalSol (1 / 2) (n + 1)) /
          (2 * cohenDenom * convDen (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n) :=
        div_pos (mul_pos two_pos (shiftMinimalSol_sign_and_abs (by norm_num) n).1)
          (mul_pos (by linarith) (euler_wallis_identity haH hbH n).1)
      rw [hsc, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      have habs : |evalCF (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n -
          continuumValue (1 / 2)| =
          2 * ((-1 : ℝ) ^ n * shiftMinimalSol (1 / 2) (n + 1)) /
            (2 * cohenDenom * convDen (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n) := by
        calc |evalCF (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n - continuumValue (1 / 2)|
            = |(-1 : ℝ) ^ n * (continuumValue (1 / 2) -
                evalCF (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n)| := by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
          _ = _ := by rw [hf, abs_of_pos hpr]
      rw [habs]
      have hmn := ne_of_gt (shiftMinimalSol_sign_and_abs (s := 1 / 2) (by norm_num) n).1
      have hqn := ne_of_gt (euler_wallis_identity haH hbH n).1
      field_simp [ne_of_gt hc_pos, hmn, hqn]
    rw [herr]
    have hn3 : 0 < (n : ℝ) ^ 3 * (8 : ℝ) ^ n := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hc_sq_hi : cohenDenom ^ 2 < (75189 / 5295465 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hc_hi (le_of_lt hc_pos) (by norm_num)
    have hc_sq_lo : (193 / 13605 : ℝ) ^ 2 < cohenDenom ^ 2 :=
      pow_lt_pow_left₀ hc_lo (by norm_num) (by norm_num)
    have hc1 : (2 / 5 : ℝ) < Real.pi / (34992 * cohenDenom ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith [hpi_lo, hc_sq_hi]
    have hc2 : 16 * Real.pi / (15309 * cohenDenom ^ 2) < 17 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hpi_hi, hc_sq_lo]
    constructor
    · calc 2 / (5 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)
          = (2 / 5 : ℝ) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by ring
        _ < (Real.pi / (34992 * cohenDenom ^ 2)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) :=
            div_lt_div_of_pos_right hc1 hn3
        _ = 4 / (cohenDenom *
              (69984 * (2 * cohenDenom / Real.pi) * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) := by
            field_simp [ne_of_gt hc_pos, ne_of_gt Real.pi_pos, ne_of_gt hn3]; norm_num
        _ < 4 / (cohenDenom * (convDen (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n /
              ((-1 : ℝ) ^ n * shiftMinimalSol (1 / 2) (n + 1)))) :=
            div_lt_div_of_pos_left (by norm_num)
              (mul_pos hc_pos (div_pos (euler_wallis_identity haH hbH n).1
                (shiftMinimalSol_sign_and_abs (by norm_num) n).1))
              (mul_lt_mul_of_pos_left hthi hc_pos)
    · calc 4 / (cohenDenom * (convDen (shiftCoeffA (1 / 2)) (shiftCoeffB (1 / 2)) n /
            ((-1 : ℝ) ^ n * shiftMinimalSol (1 / 2) (n + 1))))
          < 4 / (cohenDenom *
              ((15309 / 8 : ℝ) * (2 * cohenDenom / Real.pi) *
                (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) :=
            div_lt_div_of_pos_left (by norm_num) (by positivity)
              (mul_lt_mul_of_pos_left htlo hc_pos)
        _ = (16 * Real.pi / (15309 * cohenDenom ^ 2)) /
              ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
            field_simp [ne_of_gt hc_pos, ne_of_gt Real.pi_pos, ne_of_gt hn3]; norm_num
        _ < 17 / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := div_lt_div_of_pos_right hc2 hn3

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
  have huniv := universal_shifted_rate
  -- Specializations s = 0, pi, and s = 1/2
  obtain ⟨ha0, hb0⟩ := shift_eq_zero_coeffs
  have hpi3 : 0 < Real.pi - 3 := positive_integral_identities.2.1
  have hc_pos : 0 < cohenDenom := positive_integral_identities.2.2.2.2.2.1
  have hlimA : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
        (1 / (Real.pi - 3) - evalCF coeffA coeffB n))
      Filter.atTop (nhds (Real.pi / (486 * (Real.pi - 3) ^ 2))) := by
    have h := huniv 0 (by norm_num)
    rw [ha0, hb0, continuumValue_zero, show (0 : ℝ) - 1 = -1 by norm_num,
      padeIntegral_zero_and_one.2.2.1, mul_zero, Real.rpow_zero] at h
    convert h using 2
    field_simp [ne_of_gt hpi3]; ring
  have hlimPi : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
        (3 + convDen coeffA coeffB n / convNum coeffA coeffB n - Real.pi))
      Filter.atTop (nhds (Real.pi / 486)) := by
    have ha : ∀ i, 1 ≤ i → 0 < coeffA i := by
      rw [← ha0]; exact fun _ hi => shiftCoeffA_pos (by norm_num) hi
    have hb : ∀ i, 1 ≤ i → 0 ≤ coeffB i := by
      rw [← hb0]; exact fun _ hi => le_of_lt (shiftCoeffB_pos (by norm_num) hi)
    have hmul := hlimA.mul (el_hmissi_conjecture_a.1.inv₀ (ne_of_gt (one_div_pos.mpr hpi3))
      |>.const_mul (Real.pi - 3))
    rw [one_div, inv_inv, show Real.pi / (486 * (Real.pi - 3) ^ 2) *
        ((Real.pi - 3) * (Real.pi - 3)) = Real.pi / 486 by
      field_simp [ne_of_gt hpi3]] at hmul
    refine hmul.congr (fun n => ?_)
    have hev := (euler_wallis_identity ha hb n).2.1
    have hqn := ne_of_gt (euler_wallis_identity ha hb n).1
    have hpn : convNum coeffA coeffB n ≠ 0 :=
      ne_of_gt (convNum_pos (by simp [coeffA]) ha hb n)
    rw [hev]
    field_simp [ne_of_gt hpi3, hqn, hpn]; ring
  have hlimC : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (8 : ℝ) ^ n * (-1 : ℝ) ^ n *
        (1 / cohenDenom - evalCF cohenCoeffA cohenCoeffB n))
      Filter.atTop (nhds (Real.pi / (972 * cohenDenom ^ 2))) := by
    have h := (huniv (1 / 2) (by norm_num)).const_mul 4
    rw [continuumValue_half, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      padeIntegral_half_and_three_halves.2.2.1,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
    have hv : 4 * (2 * Real.pi / (243 * 8 * (2 * cohenDenom) ^ 2)) =
        Real.pi / (972 * cohenDenom ^ 2) := by field_simp [ne_of_gt hc_pos]; ring
    rw [hv] at h
    refine h.congr (fun n => ?_)
    have haC : ∀ i, 1 ≤ i → 0 < cohenCoeffA i := fun _ _ => by simp only [cohenCoeffA]; positivity
    have hbC : ∀ i, 1 ≤ i → 0 ≤ cohenCoeffB i := fun _ _ => by simp only [cohenCoeffB]; positivity
    have haH : ∀ i, 1 ≤ i → 0 < shiftCoeffA (1 / 2) i :=
      fun _ hi => shiftCoeffA_pos (by norm_num) hi
    have hbH : ∀ i, 1 ≤ i → 0 ≤ shiftCoeffB (1 / 2) i :=
      fun _ hi => le_of_lt (shiftCoeffB_pos (by norm_num) hi)
    rw [(euler_wallis_identity haC hbC n).2.1, (euler_wallis_identity haH hbH n).2.1]
    obtain ⟨hp, hq⟩ := cohen_conv_scaling n
    simp only [convNum, convDen, hp, hq]
    have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hqn := ne_of_gt (convDenAux_pos haH hbH n)
    rw [pow_succ]; field_simp [ne_of_gt hc_pos, h4, hqn]; ring
  -- Self-contained convergent bounds for pi and cohenDenom from n = 0, 1, 2 bracketing.
  have hcfA_vals :
      convNum coeffA coeffB 1 = 219 ∧ convDen coeffA coeffB 1 = 31 ∧
      convNum coeffA coeffB 2 = 15615 ∧ convDen coeffA coeffB 2 = 2211 ∧
      convNum coeffA coeffB 3 = 1987965 ∧ convDen coeffA coeffB 3 = 281481 := by
    norm_num [convNum, convDen, convNumAux, convDenAux, coeffA, coeffB]
  have hcfC_vals :
      convNum cohenCoeffA cohenCoeffB 1 = 13605 ∧ convDen cohenCoeffA cohenCoeffB 1 = 193 ∧
      convNum cohenCoeffA cohenCoeffB 2 = 5295465 ∧ convDen cohenCoeffA cohenCoeffB 2 = 75189 ∧
      convNum cohenCoeffA cohenCoeffB 3 = 3416931945 ∧
      convDen cohenCoeffA cohenCoeffB 3 = 48513717 := by
    norm_num [convNum, convDen, convNumAux, convDenAux, cohenCoeffA, cohenCoeffB]
  have haA : ∀ i, 1 ≤ i → 0 < coeffA i := by
    rw [← ha0]; exact fun _ hi => shiftCoeffA_pos (by norm_num) hi
  have hbA : ∀ i, 1 ≤ i → 0 ≤ coeffB i := by
    rw [← hb0]; exact fun _ hi => le_of_lt (shiftCoeffB_pos (by norm_num) hi)
  have haC : ∀ i, 1 ≤ i → 0 < cohenCoeffA i := fun _ _ => by simp only [cohenCoeffA]; positivity
  have hbC : ∀ i, 1 ≤ i → 0 ≤ cohenCoeffB i := fun _ _ => by simp only [cohenCoeffB]; positivity
  have hpi_bounds : (688 / 219 : ℝ) < Real.pi ∧ Real.pi < (49056 / 15615 : ℝ) ∧
      (6245376 / 1987965 : ℝ) < Real.pi := by
    have hb0' := el_hmissi_conjecture_a.2.2.2.1 0
    have hb1' := el_hmissi_conjecture_a.2.2.2.1 1
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, hcfA_vals] at hb0' hb1'
    exact ⟨by linarith [hb0'.2.2.1], by linarith [hb1'.2.2.2], by linarith [hb1'.2.2.1]⟩
  have hinv_pi_bounds :
      (15615 / 2211 : ℝ) < 1 / (Real.pi - 3) ∧
      1 / (Real.pi - 3) < (1987965 / 281481 : ℝ) ∧
      1 / (Real.pi - 3) < (219 / 31 : ℝ) := by
    have hb0' := el_hmissi_conjecture_a.2.2.2.1 0
    have hb1' := el_hmissi_conjecture_a.2.2.2.1 1
    rw [(euler_wallis_identity haA hbA 1).2.1] at hb0'
    rw [(euler_wallis_identity haA hbA 2).2.1, (euler_wallis_identity haA hbA 3).2.1] at hb1'
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, hcfA_vals] at hb0' hb1'
    exact ⟨hb1'.1, hb1'.2.1, hb0'.2.1⟩
  have hinv_c_bounds :
      (5295465 / 75189 : ℝ) < 1 / cohenDenom ∧
      1 / cohenDenom < (3416931945 / 48513717 : ℝ) ∧
      1 / cohenDenom < (13605 / 193 : ℝ) := by
    have hb0' := cohen_shifted_conjecture.2.2.2.1 0
    have hb1' := cohen_shifted_conjecture.2.2.2.1 1
    rw [(euler_wallis_identity haC hbC 1).2.1] at hb0'
    rw [(euler_wallis_identity haC hbC 2).2.1, (euler_wallis_identity haC hbC 3).2.1] at hb1'
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, hcfC_vals] at hb0' hb1'
    exact ⟨hb1'.2.1, hb1'.2.2.1, hb0'.2.2.1⟩
  have hc_bounds : (193 / 13605 : ℝ) < cohenDenom ∧ cohenDenom < (75189 / 5295465 : ℝ) := by
    refine ⟨?_, ?_⟩
    · have := (div_lt_div_iff₀ hc_pos (by norm_num)).mp hinv_c_bounds.2.2; linarith
    · have := (div_lt_div_iff₀ (by norm_num) hc_pos).mp hinv_c_bounds.1; linarith
  -- Assemble all six effective two-sided bounds for all n >= 1.
  have heffA : ∀ n : ℕ, 1 ≤ n →
      1 / (64 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) < |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| ∧
      |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| < 1 / (3 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [(euler_wallis_identity haA hbA 1).2.1, hcfA_vals.1, hcfA_vals.2.1, Nat.cast_one,
        one_pow, pow_one, abs_of_pos (by linarith [hinv_pi_bounds.2.2])]
      exact ⟨by linarith [hinv_pi_bounds.2.1], by linarith [hinv_pi_bounds.1]⟩
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨htlo, hthi⟩ := htA_bounds hpi3 n hn2
      have herr : |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| =
          2 / (2 * (Real.pi - 3) *
            (convDen (shiftCoeffA 0) (shiftCoeffB 0) n /
              ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1)))) := by
        have hf := shift_error_formula (s := 0) (by norm_num) n
        rw [ha0, hb0, continuumValue_zero, show (0 : ℝ) - 1 = -1 by norm_num,
          padeIntegral_zero_and_one.2.2.1] at hf
        have hpos_r : 0 < 2 * ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1)) /
            (2 * (Real.pi - 3) * convDen coeffA coeffB n) :=
          div_pos (mul_pos two_pos (shiftMinimalSol_sign_and_abs (by norm_num) n).1)
            (mul_pos (by linarith) (euler_wallis_identity haA hbA n).1)
        calc |evalCF coeffA coeffB n - 1 / (Real.pi - 3)|
            = |(-1 : ℝ) ^ n * (1 / (Real.pi - 3) - evalCF coeffA coeffB n)| := by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
          _ = _ := by
              rw [hf, abs_of_pos hpos_r, ha0, hb0]
              have hmn := ne_of_gt (shiftMinimalSol_sign_and_abs (s := 0) (by norm_num) n).1
              have hqn := ne_of_gt (euler_wallis_identity haA hbA n).1
              field_simp [ne_of_gt hpi3, hmn, hqn]
      rw [herr]
      have hn3 : 0 < (n : ℝ) ^ 3 * (8 : ℝ) ^ n := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      have ht_pos : 0 < convDen (shiftCoeffA 0) (shiftCoeffB 0) n /
          ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1)) :=
        div_pos (by rw [ha0, hb0]; exact (euler_wallis_identity haA hbA n).1)
          (shiftMinimalSol_sign_and_abs (by norm_num) n).1
      have hc1 : Real.pi / (8748 * (Real.pi - 3) ^ 2) > 1 / 64 := by
        rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hpi_bounds.1, hpi_bounds.2.1]
      have hc2 : Real.pi / ((15309 / 32 : ℝ) * (Real.pi - 3) ^ 2) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hpi_bounds.1, hpi_bounds.2.1]
      constructor
      · calc 1 / (64 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)
            = (1 / 64 : ℝ) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by ring
          _ < (Real.pi / (8748 * (Real.pi - 3) ^ 2)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) :=
              div_lt_div_of_pos_right hc1 hn3
          _ = 2 / ((Real.pi - 3) *
                (8748 * (2 * (Real.pi - 3) / Real.pi) * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) := by
              field_simp [ne_of_gt hpi3, ne_of_gt Real.pi_pos, ne_of_gt hn3]
          _ < 2 / (2 * (Real.pi - 3) * (convDen (shiftCoeffA 0) (shiftCoeffB 0) n /
                ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1)))) := by
              refine div_lt_div_of_pos_left two_pos (by positivity) ?_
              have := mul_lt_mul_of_pos_left hthi hpi3; linarith
      · calc 2 / (2 * (Real.pi - 3) * (convDen (shiftCoeffA 0) (shiftCoeffB 0) n /
              ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1))))
            < 2 / ((Real.pi - 3) *
                ((15309 / 32 : ℝ) * (2 * (Real.pi - 3) / Real.pi) *
                  (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) := by
              refine div_lt_div_of_pos_left two_pos (by positivity) ?_
              have := mul_lt_mul_of_pos_left htlo hpi3; linarith
          _ = (Real.pi / ((15309 / 32 : ℝ) * (Real.pi - 3) ^ 2)) /
                ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
              field_simp [ne_of_gt hpi3, ne_of_gt Real.pi_pos, ne_of_gt hn3]
          _ < (1 / 3 : ℝ) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := div_lt_div_of_pos_right hc2 hn3
          _ = 1 / (3 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by ring
  have heffPi : ∀ n : ℕ, 1 ≤ n →
      1 / (3200 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) <
        |Real.pi - (3 + convDen coeffA coeffB n / convNum coeffA coeffB n)| ∧
      |Real.pi - (3 + convDen coeffA coeffB n / convNum coeffA coeffB n)| <
        1 / (150 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [hcfA_vals.1, hcfA_vals.2.1, Nat.cast_one, one_pow, pow_one,
        show (3 : ℝ) + 31 / 219 = 688 / 219 by norm_num,
        abs_of_pos (by linarith [hpi_bounds.1])]
      exact ⟨by linarith [hpi_bounds.2.2], by linarith [hpi_bounds.2.1]⟩
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨htlo, hthi⟩ := htA_bounds hpi3 n hn2
      have hpn_pos : 0 < convNum coeffA coeffB n :=
        convNum_pos (by simp [coeffA]) haA hbA n
      have hqn_pos : 0 < convDen coeffA coeffB n := (euler_wallis_identity haA hbA n).1
      -- Identity: |pi - (3 + Q_n/P_n)| = (pi - 3) * (Q_n / P_n) * |P_n/Q_n - 1/(pi-3)|
      have hrel : |Real.pi - (3 + convDen coeffA coeffB n / convNum coeffA coeffB n)| =
          (Real.pi - 3) * (convDen coeffA coeffB n / convNum coeffA coeffB n) *
            |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| := by
        have h1 : Real.pi - (3 + convDen coeffA coeffB n / convNum coeffA coeffB n) =
            (Real.pi - 3) * (convDen coeffA coeffB n / convNum coeffA coeffB n) *
              (convNum coeffA coeffB n / convDen coeffA coeffB n - 1 / (Real.pi - 3)) := by
          field_simp [ne_of_gt hpi3, ne_of_gt hpn_pos, ne_of_gt hqn_pos]; ring
        rw [(euler_wallis_identity haA hbA n).2.1, h1, abs_mul, abs_mul,
          abs_of_pos hpi3, abs_of_pos (div_pos hqn_pos hpn_pos)]
      -- Rational enclosure 31/219 < Q_n / P_n < 2211/15615 for all n >= 2.
      have hqp_bounds : (31 / 219 : ℝ) < convDen coeffA coeffB n / convNum coeffA coeffB n ∧
          convDen coeffA coeffB n / convNum coeffA coeffB n ≤ (2211 / 15615 : ℝ) := by
        have h1 : evalCF coeffA coeffB n < evalCF coeffA coeffB 1 := by
          rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
          · exact lt_trans (el_hmissi_conjecture_a.2.2.2.1 k).1
              (el_hmissi_conjecture_a.2.2.2.1 0).2.1
          · have hk1 : 1 ≤ k := by omega
            have hanti : ∀ j : ℕ, evalCF coeffA coeffB (2 * (j + 1) + 1) <
                evalCF coeffA coeffB (2 * j + 1) := fun j => by
              have h := (shifted_continuum_cf.1 0 (by norm_num)).2.2.2.1 j
              rw [ha0, hb0] at h; exact h.2.2.2
            have hind : ∀ j : ℕ, 1 ≤ j →
                evalCF coeffA coeffB (2 * j + 1) < evalCF coeffA coeffB 1 := by
              intro j hj; induction j with
              | zero => omega
              | succ r ih =>
                by_cases hr0 : r = 0
                · subst hr0; simpa using hanti 0
                · exact lt_trans (hanti r) (ih (by omega))
            exact hind k hk1
        have h2 : evalCF coeffA coeffB 2 ≤ evalCF coeffA coeffB n := by
          rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
          · have hk1 : 1 ≤ k := by omega
            have hmono : ∀ j : ℕ, evalCF coeffA coeffB (2 * j) <
                evalCF coeffA coeffB (2 * (j + 1)) := fun j => by
              have h := (shifted_continuum_cf.1 0 (by norm_num)).2.2.2.1 j
              rw [ha0, hb0] at h; exact h.1
            have hind : ∀ j : ℕ, 1 ≤ j →
                evalCF coeffA coeffB 2 ≤ evalCF coeffA coeffB (2 * j) := by
              intro j hj; induction j with
              | zero => omega
              | succ r ih =>
                by_cases hr0 : r = 0
                · subst hr0; exact le_rfl
                · exact le_of_lt (lt_of_le_of_lt (ih (by omega)) (hmono r))
            exact hind k hk1
          · exact le_of_lt (lt_trans (el_hmissi_conjecture_a.2.2.2.1 1).1
              (el_hmissi_conjecture_a.2.2.2.1 k).2.1)
        rw [(euler_wallis_identity haA hbA n).2.1, (euler_wallis_identity haA hbA 1).2.1,
          hcfA_vals.1, hcfA_vals.2.1] at h1
        rw [(euler_wallis_identity haA hbA n).2.1, (euler_wallis_identity haA hbA 2).2.1,
          hcfA_vals.2.2.1, hcfA_vals.2.2.2.1] at h2
        refine ⟨?_, ?_⟩
        · rw [div_lt_div_iff₀ (by norm_num) hpn_pos]
          have := (div_lt_div_iff₀ hqn_pos (by norm_num)).mp h1; linarith
        · rw [div_le_div_iff₀ hpn_pos (by norm_num)]
          have := (div_le_div_iff₀ (by norm_num) hqn_pos).mp h2; linarith
      have herr : |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| =
          2 / (2 * (Real.pi - 3) *
            (convDen (shiftCoeffA 0) (shiftCoeffB 0) n /
              ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1)))) := by
        have hf := shift_error_formula (s := 0) (by norm_num) n
        rw [ha0, hb0, continuumValue_zero, show (0 : ℝ) - 1 = -1 by norm_num,
          padeIntegral_zero_and_one.2.2.1] at hf
        have hpr : 0 < 2 * ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1)) /
            (2 * (Real.pi - 3) * convDen coeffA coeffB n) :=
          div_pos (mul_pos two_pos (shiftMinimalSol_sign_and_abs (by norm_num) n).1)
            (mul_pos (by linarith) hqn_pos)
        calc |evalCF coeffA coeffB n - 1 / (Real.pi - 3)|
            = |(-1 : ℝ) ^ n * (1 / (Real.pi - 3) - evalCF coeffA coeffB n)| := by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
          _ = _ := by
              rw [hf, abs_of_pos hpr, ha0, hb0]
              have hmn := ne_of_gt (shiftMinimalSol_sign_and_abs (s := 0) (by norm_num) n).1
              field_simp [ne_of_gt hpi3, hmn, ne_of_gt hqn_pos]
      have hn3 : 0 < (n : ℝ) ^ 3 * (8 : ℝ) ^ n := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      have heA_lo : (Real.pi / (8748 * (Real.pi - 3) ^ 2)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) <
          |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| := by
        rw [herr]
        calc (Real.pi / (8748 * (Real.pi - 3) ^ 2)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n)
            = 2 / ((Real.pi - 3) *
                (8748 * (2 * (Real.pi - 3) / Real.pi) * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) := by
              field_simp [ne_of_gt hpi3, ne_of_gt Real.pi_pos, ne_of_gt hn3]
          _ < _ := div_lt_div_of_pos_left two_pos (by
              have := (shiftMinimalSol_sign_and_abs (s := 0) (by norm_num) n).1
              rw [ha0, hb0]; positivity)
              (by have := mul_lt_mul_of_pos_left hthi hpi3; linarith)
      have heA_hi : |evalCF coeffA coeffB n - 1 / (Real.pi - 3)| <
          (Real.pi / ((15309 / 32 : ℝ) * (Real.pi - 3) ^ 2)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
        rw [herr]
        calc 2 / (2 * (Real.pi - 3) * (convDen (shiftCoeffA 0) (shiftCoeffB 0) n /
              ((-1 : ℝ) ^ n * shiftMinimalSol 0 (n + 1))))
            < 2 / ((Real.pi - 3) *
                ((15309 / 32 : ℝ) * (2 * (Real.pi - 3) / Real.pi) *
                  (n : ℝ) ^ 3 * (8 : ℝ) ^ n)) :=
              div_lt_div_of_pos_left two_pos (by positivity)
                (by have := mul_lt_mul_of_pos_left htlo hpi3; linarith)
          _ = _ := by field_simp [ne_of_gt hpi3, ne_of_gt Real.pi_pos, ne_of_gt hn3]
      rw [hrel]
      constructor
      · have hc1 : (1 / 3200 : ℝ) <
            (31 / 219 : ℝ) * Real.pi / (8748 * (Real.pi - 3)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          linarith [hpi_bounds.1, hpi_bounds.2.1]
        calc 1 / (3200 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n)
            = (1 / 3200 : ℝ) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by ring
          _ < ((31 / 219 : ℝ) * Real.pi / (8748 * (Real.pi - 3))) /
                ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := div_lt_div_of_pos_right hc1 hn3
          _ = (Real.pi - 3) * (31 / 219 : ℝ) *
                ((Real.pi / (8748 * (Real.pi - 3) ^ 2)) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n)) := by
              field_simp [ne_of_gt hpi3, ne_of_gt hn3]
          _ < _ := mul_lt_mul'' (mul_lt_mul_of_pos_left hqp_bounds.1 hpi3) heA_lo
              (by positivity) (by positivity)
      · have hc2 : (2211 / 15615 : ℝ) * Real.pi / ((15309 / 32 : ℝ) * (Real.pi - 3)) <
            (1 / 150 : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [hpi_bounds.1, hpi_bounds.2.1]
        calc (Real.pi - 3) * (convDen coeffA coeffB n / convNum coeffA coeffB n) *
              |evalCF coeffA coeffB n - 1 / (Real.pi - 3)|
            < (Real.pi - 3) * (2211 / 15615 : ℝ) *
                ((Real.pi / ((15309 / 32 : ℝ) * (Real.pi - 3) ^ 2)) /
                  ((n : ℝ) ^ 3 * (8 : ℝ) ^ n)) :=
              mul_lt_mul_of_pos_of_nonneg (mul_le_mul_of_nonneg_left hqp_bounds.2 (le_of_lt hpi3))
                heA_hi (by positivity) (by positivity)
          _ = ((2211 / 15615 : ℝ) * Real.pi / ((15309 / 32 : ℝ) * (Real.pi - 3))) /
                ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by
              field_simp [ne_of_gt hpi3, ne_of_gt hn3]
          _ < (1 / 150 : ℝ) / ((n : ℝ) ^ 3 * (8 : ℝ) ^ n) := div_lt_div_of_pos_right hc2 hn3
          _ = 1 / (150 * (n : ℝ) ^ 3 * (8 : ℝ) ^ n) := by ring
  have heffC := effective_bounds_cohen haC hbC hc_pos hc_bounds.1 hc_bounds.2
    hcfC_vals.1 hcfC_vals.2.1 (by linarith [hinv_c_bounds.1]) (by linarith [hinv_c_bounds.2.1])
    hpi_bounds.1 (by linarith [hpi_bounds.2.1])
  exact ⟨huniv, hlimA, hlimPi, hlimC, heffA, heffPi, heffC⟩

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
  have hbasis : ∀ n : ℕ,
      Y n = Y 0 * convNumAux (shiftCoeffA s) (shiftCoeffB s) n +
        (Y 1 - shiftCoeffA s 0 * Y 0) * convDenAux (shiftCoeffA s) (shiftCoeffB s) n :=
    rec_sol_unique s hY (fun k => by simp only [convNumAux, convDenAux]; ring)
      (by simp [convNumAux, convDenAux]) (by simp [convNumAux, convDenAux]; ring)
  have ha : ∀ i, 1 ≤ i → 0 < shiftCoeffA s i := fun _ hi => shiftCoeffA_pos hs hi
  have hb : ∀ i, 1 ≤ i → 0 ≤ shiftCoeffB s i := fun _ hi => le_of_lt (shiftCoeffB_pos hs hi)
  have htend := (shifted_continuum_cf.1 s hs).2.1
  have hlim : Filter.Tendsto
      (fun n : ℕ => Y (n + 1) / convDen (shiftCoeffA s) (shiftCoeffB s) n)
      Filter.atTop (nhds (Y 1 + (continuumValue s - shiftCoeffA s 0) * Y 0)) := by
    have h1 := (htend.const_mul (Y 0)).add_const (Y 1 - shiftCoeffA s 0 * Y 0)
    rw [show Y 0 * continuumValue s + (Y 1 - shiftCoeffA s 0 * Y 0) =
      Y 1 + (continuumValue s - shiftCoeffA s 0) * Y 0 by ring] at h1
    refine h1.congr (fun n => ?_)
    have hqn := ne_of_gt (euler_wallis_identity ha hb n).1
    rw [(euler_wallis_identity ha hb n).2.1, hbasis (n + 1)]
    simp only [convNum, convDen] at hqn ⊢
    field_simp [hqn]
  refine ⟨hlim, ⟨fun h0 => ?_, fun heq => ?_⟩⟩
  · have := tendsto_nhds_unique hlim h0; linarith
  · rwa [show Y 1 + (continuumValue s - shiftCoeffA s 0) * Y 0 = 0 by linarith] at hlim

/-- Main theorem (MathOverflow 518279, Maher EL HMISSI, November 28, 2026, Formula (1)):
the polynomial continued fraction with partial denominators `a(n) = 7 * n ^ 2 + 17 * n + 7` and
partial numerators `b(n) = 2 * n ^ 2 * (2 * n - 1) ^ 2` converges to `1 / (pi - 3)`. -/
theorem mo_518279 :
    Filter.Tendsto (evalCF coeffA coeffB) Filter.atTop (nhds (1 / (Real.pi - 3))) :=
  el_hmissi_conjecture_a.1

end Mathoverflow518279

end
