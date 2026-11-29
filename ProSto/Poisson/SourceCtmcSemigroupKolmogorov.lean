import ProSto.Poisson.SourceCtmcTransitionKernel
import ProSto.Poisson.SourceIncludedHarmonizedKernel
import ProSto.Poisson.SourceCtmcConstantRateGenerator
import ProSto.Poisson.SourceCtmcConstantRate
import ProSto.Poisson.SourceCtmcSynthesis
import ProSto.Poisson.PoissonCountMarginalFromArrivals
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.PeriodReturnKernelClosure
import ProSto.Markov.InvariantTransientDominatedLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Source bindings for ch-poisson.tex lines 1889–1914 (section «semi-groupe et équations de
Kolmogorov»), proved by uniformization for generators with bounded exit rates
`sup_x −Q(x,x) < ∞`, and in full for a finite state space.

* `P_t(x,y) = ℙ(X_t = y | X_0 = x)` is the elementary conditional probability of the accepted
  original construction (`SourceCtmcOriginalConstruction.transitionKernel`), defined at states
  charged by the initial law.  Statements about all states use a family `F z` of constructions
  with the same generator and `F z` charging `z` (`sourceCtmcPointKernel`); such families exist
  (`source_ctmc_point_start_family`) and the kernel does not depend on the construction
  (`source_ctmc_transition_kernel_intrinsic`).
* Key identity: if `−Q(x,x) ≤ c` then `P_t = ∑_n e^{-ct}(ct)^n/n! P_h^n` with the harmonized
  kernel `P_h = I + Q/c`: the accepted harmonized path-law equality (remark `choix-La-Q`) reduces
  to a constant-rate chain `X_t = Z_{N_t}` with `N` a `PPS(c)` independent of `Z`.
* From it: Markov semigroup / Chapman–Kolmogorov, backward and forward Kolmogorov equations with
  right derivative at `0`, `Q = ∂_{0+} P_t`, minimality among nonnegative solutions, and
  `P_t = e^{tQ}` for finite `E`.

Not covered here: unbounded exit rates (the general countable case of items (i)–(ii)). -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology Nat
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

/-- Poisson weights `e^{-r} r^n / n!` for a real parameter. -/
def ctmcUnifWeight (r : ℝ) (n : ℕ) : ℝ := Real.exp (-r) * r ^ n / (n ! : ℝ)

theorem ctmcUnifWeight_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ ctmcUnifWeight r n := by
  unfold ctmcUnifWeight; positivity

theorem ctmcUnifWeight_le_one {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : ctmcUnifWeight r n ≤ 1 := by
  unfold ctmcUnifWeight
  have h := Real.pow_div_factorial_le_exp r hr n
  rw [mul_div_assoc]
  calc Real.exp (-r) * (r ^ n / n !) ≤ Real.exp (-r) * Real.exp r :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem hasSum_pow_div_factorial_real (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (n ! : ℝ)) (Real.exp r) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
  rwa [← Real.exp_eq_exp_ℝ] at h

theorem hasSum_ctmcUnifWeight (r : ℝ) : HasSum (ctmcUnifWeight r) 1 := by
  have h := (hasSum_pow_div_factorial_real r).mul_left (Real.exp (-r))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  convert h using 1
  funext n; unfold ctmcUnifWeight; ring

theorem ctmcUnifWeight_zero_param (n : ℕ) : ctmcUnifWeight 0 n = if n = 0 then 1 else 0 := by
  unfold ctmcUnifWeight; cases n <;> simp

/-- Convolution of Poisson weights (binomial theorem). -/
theorem ctmcUnifWeight_antidiagonal (r s : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ctmcUnifWeight r p.1 * ctmcUnifWeight s p.2 =
      ctmcUnifWeight (r + s) n := by
  unfold ctmcUnifWeight
  rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.cast_choose ℝ hk', neg_add, Real.exp_add]
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : ((n - k) ! : ℝ) ≠ 0 := by positivity
  have h3 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- The uniformized kernel `∑_n e^{-r} r^n/n! K^n(x,y)`. -/
def ctmcUnifKernel {E : Type*} [Countable E] (K : E → E → ℝ≥0∞) (r : ℝ) (x y : E) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (ctmcUnifWeight r n) * countableKernelPower K n x y

variable {E : Type*} [Countable E]

theorem ctmcUnifKernel_zero (K : E → E → ℝ≥0∞) (x y : E) :
    ctmcUnifKernel K 0 x y = if x = y then 1 else 0 := by
  unfold ctmcUnifKernel
  rw [tsum_eq_single 0]
  · simp [ctmcUnifWeight_zero_param, countableKernelPower]
  · intro n hn; simp [ctmcUnifWeight_zero_param, hn]

theorem ctmcUnifKernel_row_sum (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {r : ℝ}
    (hr : 0 ≤ r) (x : E) : ∑' y, ctmcUnifKernel K r x y = 1 := by
  unfold ctmcUnifKernel
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, countableKernelPower_row_sum K hK, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (ctmcUnifWeight_nonneg hr) (hasSum_ctmcUnifWeight r).summable,
    (hasSum_ctmcUnifWeight r).tsum_eq, ENNReal.ofReal_one]

theorem ctmcUnifKernel_le_one (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {r : ℝ}
    (hr : 0 ≤ r) (x y : E) : ctmcUnifKernel K r x y ≤ 1 := by
  rw [← ctmcUnifKernel_row_sum K hK hr x]; exact ENNReal.le_tsum y

theorem ctmcUnifKernel_ne_top (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {r : ℝ}
    (hr : 0 ≤ r) (x y : E) : ctmcUnifKernel K r x y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ctmcUnifKernel_le_one K hK hr x y)

/-- Chapman–Kolmogorov for the uniformized kernel. -/
theorem ctmcUnifKernel_add (K : E → E → ℝ≥0∞) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : E) :
    ctmcUnifKernel K (r + s) x y = ∑' z, ctmcUnifKernel K r x z * ctmcUnifKernel K s z y := by
  unfold ctmcUnifKernel
  -- right-hand side as a double series over (a,b)
  have hR : (∑' z, (∑' a, ENNReal.ofReal (ctmcUnifWeight r a) * countableKernelPower K a x z) *
      (∑' b, ENNReal.ofReal (ctmcUnifWeight s b) * countableKernelPower K b z y)) =
      ∑' p : ℕ × ℕ, ENNReal.ofReal (ctmcUnifWeight r p.1) * ENNReal.ofReal (ctmcUnifWeight s p.2) *
        countableKernelPower K (p.1 + p.2) x y := by
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    apply tsum_congr; intro a
    rw [ENNReal.tsum_comm]
    apply tsum_congr; intro b
    rw [countableKernelPower_add, ← ENNReal.tsum_mul_left]
    apply tsum_congr; intro z
    ring
  rw [hR]
  have hL : ∀ n, ENNReal.ofReal (ctmcUnifWeight (r + s) n) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ENNReal.ofReal (ctmcUnifWeight r p.1) * ENNReal.ofReal (ctmcUnifWeight s p.2) := by
    intro n
    rw [← ctmcUnifWeight_antidiagonal, ENNReal.ofReal_sum_of_nonneg
      (fun p _ => mul_nonneg (ctmcUnifWeight_nonneg hr _) (ctmcUnifWeight_nonneg hs _))]
    apply Finset.sum_congr rfl; intro p _
    rw [ENNReal.ofReal_mul (ctmcUnifWeight_nonneg hr _)]
  simp_rw [hL, Finset.sum_mul]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq]
  rw [ENNReal.tsum_sigma']
  apply tsum_congr; intro n
  rw [← Finset.sum_finset_coe, tsum_fintype]
  apply Finset.sum_congr rfl
  rintro ⟨p, hp⟩ _
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk]
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]


theorem summable_pow_div_factorial_shift (x : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * x ^ (n - 1) / (n ! : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  refine (Real.summable_pow_div_factorial x).congr fun n => ?_
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- Derivative of a weighted exponential series with bounded coefficients. -/
theorem hasDerivAt_expSeries_coeff (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (c t : ℝ) :
    HasDerivAt (fun y => ∑' n, a n * (c * y) ^ n / (n ! : ℝ))
      (c * ∑' n, a (n + 1) * (c * t) ^ n / (n ! : ℝ)) t := by
  set R : ℝ := |t| + 1
  let g : ℕ → ℝ → ℝ := fun n y => a n * (c * y) ^ n / (n ! : ℝ)
  let g' : ℕ → ℝ → ℝ := fun n y => a n * ((n : ℝ) * (c * y) ^ (n - 1) * c) / (n ! : ℝ)
  let u : ℕ → ℝ := fun n => |c| * ((n : ℝ) * (|c| * R) ^ (n - 1) / (n ! : ℝ))
  have hu : Summable u := (summable_pow_div_factorial_shift (|c| * R)).mul_left |c|
  have hg : ∀ n y, y ∈ Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have h1 : HasDerivAt (fun y => c * y) c y := by simpa using (hasDerivAt_id y).const_mul c
    have h2 := h1.pow n
    have h3 := (h2.const_mul (a n)).div_const (n ! : ℝ)
    convert h3 using 1
  have hg' : ∀ n y, y ∈ Ioo (-R) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    simp only [g', u, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (n ! : ℝ))]
    simp only [abs_mul, abs_pow, Nat.abs_cast]
    have hcy : |c| * |y| ≤ |c| * R := mul_le_mul_of_nonneg_left hyR (abs_nonneg c)
    have hp : (|c| * |y|) ^ (n - 1) ≤ (|c| * R) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hcy _
    have hfac : (0:ℝ) < n ! := by positivity
    rw [div_le_iff₀ hfac]
    have : |a n| * ((n : ℝ) * (|c| * |y|) ^ (n - 1) * |c|) ≤
        1 * ((n : ℝ) * (|c| * R) ^ (n - 1) * |c|) := by
      apply mul_le_mul (ha n) _ (by positivity) zero_le_one
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))
        (abs_nonneg c)
    calc _ ≤ 1 * ((n : ℝ) * (|c| * R) ^ (n - 1) * |c|) := this
      _ = _ := by field_simp
  have ht : t ∈ Ioo (-R) R := by
    constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
  have h0 : Summable (fun n => g n t) := by
    refine Summable.of_norm_bounded (g := fun n => (|c * t|) ^ n / (n ! : ℝ))
      (Real.summable_pow_div_factorial _) fun n => ?_
    simp only [g, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0:ℝ) < (n ! : ℝ))]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc |a n| * (|c| * |t|) ^ n ≤ 1 * (|c| * |t|) ^ n :=
          mul_le_mul_of_nonneg_right (ha n) (by positivity)
      _ = _ := one_mul _
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' ht h0 ht
  convert hd using 1
  have hs' : Summable (fun n => g' n t) :=
    Summable.of_norm_bounded hu fun n => hg' n t ht
  rw [hs'.tsum_eq_zero_add]
  simp only [g', Nat.cast_zero, zero_mul, mul_zero, zero_div, zero_add]
  rw [← tsum_mul_left]
  apply tsum_congr; intro n
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp


theorem ctmcUnifWeight_series_eq (a : ℕ → ℝ) (c y : ℝ) :
    ∑' n, ctmcUnifWeight (c * y) n * a n =
      Real.exp (-(c * y)) * ∑' n, a n * (c * y) ^ n / (n ! : ℝ) := by
  rw [← tsum_mul_left]
  apply tsum_congr; intro n; unfold ctmcUnifWeight; ring

/-- Derivative of `t ↦ ∑ₙ e^{-ct}(ct)ⁿ/n! aₙ` for bounded coefficients. -/
theorem hasDerivAt_unifSeries (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (c t : ℝ) :
    HasDerivAt (fun y => ∑' n, ctmcUnifWeight (c * y) n * a n)
      (-c * ∑' n, ctmcUnifWeight (c * t) n * a n +
        c * ∑' n, ctmcUnifWeight (c * t) n * a (n + 1)) t := by
  simp_rw [ctmcUnifWeight_series_eq]
  have he : HasDerivAt (fun y => Real.exp (-(c * y))) (Real.exp (-(c * t)) * (-c)) t := by
    have : HasDerivAt (fun y => -(c * y)) (-c) t := by
      convert (hasDerivAt_id t).const_mul (-c) using 1
      · funext y; simp
      · simp
    exact this.exp
  have hh := hasDerivAt_expSeries_coeff a ha c t
  have hb : ∀ n, |a (n + 1)| ≤ 1 := fun n => ha (n + 1)
  convert he.mul hh using 1
  ring

variable {E : Type*} [Countable E]

/-- Real entries of the uniformized kernel, as a function of time. -/
def ctmcUnifReal (K : E → E → ℝ≥0∞) (c t : ℝ) (x y : E) : ℝ :=
  (ctmcUnifKernel K (c * t) x y).toReal

theorem countableKernelPower_toReal_le_one (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (n : ℕ) (x y : E) : |(countableKernelPower K n x y).toReal| ≤ 1 := by
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact countableKernelPower_le_one K hK n x y)

theorem countableKernelPower_ne_top (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (n : ℕ) (x y : E) : countableKernelPower K n x y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (countableKernelPower_le_one K hK n x y)

theorem ctmcUnifReal_eq_tsum (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {c t : ℝ}
    (hct : 0 ≤ c * t) (x y : E) :
    ctmcUnifReal K c t x y =
      ∑' n, ctmcUnifWeight (c * t) n * (countableKernelPower K n x y).toReal := by
  unfold ctmcUnifReal ctmcUnifKernel
  rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (countableKernelPower_ne_top K hK n x y))]
  apply tsum_congr; intro n
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ctmcUnifWeight_nonneg hct n)]

theorem ctmcUnifKernel_shift_forward (K : E → E → ℝ≥0∞) (r : ℝ) (x y : E) :
    ∑' n, ENNReal.ofReal (ctmcUnifWeight r n) * countableKernelPower K (n + 1) x y =
      ∑' z, ctmcUnifKernel K r x z * K z y := by
  unfold ctmcUnifKernel
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro n
  change _ * countableKernelComp (countableKernelPower K n) K x y = _
  unfold countableKernelComp
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro z; ring

theorem countableKernelPower_succ_left (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E) :
    countableKernelPower K (n + 1) x y = ∑' z, K x z * countableKernelPower K n z y := by
  rw [add_comm, countableKernelPower_add]
  apply tsum_congr; intro z
  congr 1
  change countableKernelComp (countableKernelPower K 0) K x z = K x z
  unfold countableKernelComp countableKernelPower
  rw [tsum_eq_single x]
  · simp
  · intro w hw; simp [Ne.symm hw]

theorem ctmcUnifKernel_shift_backward (K : E → E → ℝ≥0∞) (r : ℝ) (x y : E) :
    ∑' n, ENNReal.ofReal (ctmcUnifWeight r n) * countableKernelPower K (n + 1) x y =
      ∑' z, K x z * ctmcUnifKernel K r z y := by
  unfold ctmcUnifKernel
  simp_rw [← ENNReal.tsum_mul_left, countableKernelPower_succ_left, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro n
  apply tsum_congr; intro z; ring

/-- The real shifted series equals a real kernel product. -/
theorem ctmcUnif_shift_real (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {c t : ℝ}
    (hct : 0 ≤ c * t) (x y : E) :
    (∑' n, ctmcUnifWeight (c * t) n * (countableKernelPower K (n + 1) x y).toReal =
      ∑' z, ctmcUnifReal K c t x z * (K z y).toReal) ∧
    (∑' n, ctmcUnifWeight (c * t) n * (countableKernelPower K (n + 1) x y).toReal =
      ∑' z, (K x z).toReal * ctmcUnifReal K c t z y) := by
  have hKf : ∀ z y, K z y ≠ ∞ := fun z y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hK z) ▸ ENNReal.le_tsum y)
  have hL : ∑' n, ctmcUnifWeight (c * t) n * (countableKernelPower K (n + 1) x y).toReal =
      (∑' n, ENNReal.ofReal (ctmcUnifWeight (c * t) n) * countableKernelPower K (n + 1) x y).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (countableKernelPower_ne_top K hK _ x y))]
    apply tsum_congr; intro n
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ctmcUnifWeight_nonneg hct n)]
  constructor
  · rw [hL, ctmcUnifKernel_shift_forward, ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top
      (ctmcUnifKernel_ne_top K hK hct x z) (hKf z y))]
    apply tsum_congr; intro z; rw [ENNReal.toReal_mul]; rfl
  · rw [hL, ctmcUnifKernel_shift_backward, ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top
      (hKf x z) (ctmcUnifKernel_ne_top K hK hct z y))]
    apply tsum_congr; intro z; rw [ENNReal.toReal_mul]; rfl

/-- Kolmogorov equations for the uniformized kernel `p_t = ∑ e^{-ct}(ct)ⁿ/n! Kⁿ`, with
`Q = c (K − I)`: backward and forward, as derivatives within `[0,∞)` (right derivative at `0`). -/
theorem ctmcUnif_kolmogorov (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {c : ℝ} (hc : 0 < c)
    (Q : E → E → ℝ) (hQ : ∀ x y, Q x y = c * ((K x y).toReal - if x = y then 1 else 0))
    {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    Summable (fun z => Q x z * ctmcUnifReal K c t z y) ∧
    HasDerivWithinAt (fun s => ctmcUnifReal K c s x y)
      (∑' z, Q x z * ctmcUnifReal K c t z y) (Ici 0) t ∧
    Summable (fun z => ctmcUnifReal K c t x z * Q z y) ∧
    HasDerivWithinAt (fun s => ctmcUnifReal K c s x y)
      (∑' z, ctmcUnifReal K c t x z * Q z y) (Ici 0) t := by
  have hct : 0 ≤ c * t := mul_nonneg hc.le ht
  have hKf : ∀ z y, K z y ≠ ∞ := fun z y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hK z) ▸ ENNReal.le_tsum y)
  have hKs : ∀ z, Summable (fun y => (K z y).toReal) := fun z =>
    ENNReal.summable_toReal (by rw [hK z]; exact ENNReal.one_ne_top)
  have hp01 : ∀ z w, 0 ≤ ctmcUnifReal K c t z w ∧ ctmcUnifReal K c t z w ≤ 1 := fun z w =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact ctmcUnifKernel_le_one K hK hct z w)⟩
  have hps : ∀ z, Summable (fun w => ctmcUnifReal K c t z w) := fun z =>
    ENNReal.summable_toReal (by rw [ctmcUnifKernel_row_sum K hK hct z]; exact ENNReal.one_ne_top)
  -- derivative of the analytic extension
  have hD := hasDerivAt_unifSeries (fun n => (countableKernelPower K n x y).toReal)
    (countableKernelPower_toReal_le_one K hK · x y) c t
  have hext : ∀ s ∈ Ici (0:ℝ), ctmcUnifReal K c s x y =
      ∑' n, ctmcUnifWeight (c * s) n * (countableKernelPower K n x y).toReal :=
    fun s hs => ctmcUnifReal_eq_tsum K hK (mul_nonneg hc.le hs) x y
  have hW : HasDerivWithinAt (fun s => ctmcUnifReal K c s x y)
      (-c * ctmcUnifReal K c t x y +
        c * ∑' n, ctmcUnifWeight (c * t) n * (countableKernelPower K (n + 1) x y).toReal)
      (Ici 0) t := by
    rw [hext t ht]
    exact hD.hasDerivWithinAt.congr (fun s hs => hext s hs) (hext t ht)
  obtain ⟨hfw, hbw⟩ := ctmcUnif_shift_real K hK hct x y
  -- backward sums
  have hb1 : Summable (fun z => (K x z).toReal * ctmcUnifReal K c t z y) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg ENNReal.toReal_nonneg (hp01 z y).1)
      (by
        intro w
        have h0 : 0 ≤ (K x w).toReal := ENNReal.toReal_nonneg
        simpa using mul_le_mul_of_nonneg_left (hp01 w y).2 h0) (hKs x)
  have hdelta : ∀ (f : E → ℝ) (w : E), Summable (fun z => (if w = z then 1 else 0) * f z) ∧
      ∑' z, (if w = z then 1 else 0) * f z = f w := by
    intro f w
    have h : (fun z => (if w = z then (1:ℝ) else 0) * f z) = fun z => if z = w then f w else 0 := by
      funext z; by_cases h : w = z
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h]
    exact ⟨summable_of_ne_finset_zero (s := {w}) (fun z hz => by simp at hz; simp [hz]),
      tsum_ite_eq w (fun _ => f w)⟩
  have hbQ : (fun z => Q x z * ctmcUnifReal K c t z y) = fun z =>
      c * ((K x z).toReal * ctmcUnifReal K c t z y) -
        c * ((if x = z then 1 else 0) * ctmcUnifReal K c t z y) := by
    funext z; rw [hQ]; ring
  have hbS : Summable (fun z => Q x z * ctmcUnifReal K c t z y) := by
    rw [hbQ]; exact (hb1.mul_left c).sub ((hdelta _ x).1.mul_left c)
  have hbT : ∑' z, Q x z * ctmcUnifReal K c t z y =
      -c * ctmcUnifReal K c t x y + c * ∑' z, (K x z).toReal * ctmcUnifReal K c t z y := by
    rw [hbQ, (hb1.mul_left c).tsum_sub ((hdelta _ x).1.mul_left c), tsum_mul_left, tsum_mul_left,
      (hdelta _ x).2]
    ring
  -- forward sums
  have hf1 : Summable (fun z => ctmcUnifReal K c t x z * (K z y).toReal) := by
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (hp01 x z).1 ENNReal.toReal_nonneg)
      (fun z => ?_) (hps x)
    have hle : (K z y).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one, ← hK z]; exact ENNReal.le_tsum y)
    simpa using mul_le_mul_of_nonneg_left hle (hp01 x z).1
  have hdelta' : Summable (fun z => ctmcUnifReal K c t x z * (if z = y then 1 else 0)) ∧
      ∑' z, ctmcUnifReal K c t x z * (if z = y then 1 else 0) = ctmcUnifReal K c t x y := by
    have h : (fun z => ctmcUnifReal K c t x z * (if z = y then (1:ℝ) else 0)) =
        fun z => if z = y then ctmcUnifReal K c t x y else 0 := by
      funext z; by_cases h : z = y
      · subst h; simp
      · simp [h]
    rw [h]
    exact ⟨summable_of_ne_finset_zero (s := {y}) (fun z hz => by simp at hz; simp [hz]),
      tsum_ite_eq y (fun _ => ctmcUnifReal K c t x y)⟩
  have hfQ : (fun z => ctmcUnifReal K c t x z * Q z y) = fun z =>
      c * (ctmcUnifReal K c t x z * (K z y).toReal) -
        c * (ctmcUnifReal K c t x z * (if z = y then 1 else 0)) := by
    funext z; rw [hQ]; ring
  have hfS : Summable (fun z => ctmcUnifReal K c t x z * Q z y) := by
    rw [hfQ]; exact (hf1.mul_left c).sub (hdelta'.1.mul_left c)
  have hfT : ∑' z, ctmcUnifReal K c t x z * Q z y =
      -c * ctmcUnifReal K c t x y + c * ∑' z, ctmcUnifReal K c t x z * (K z y).toReal := by
    rw [hfQ, (hf1.mul_left c).tsum_sub (hdelta'.1.mul_left c), tsum_mul_left, tsum_mul_left,
      hdelta'.2]
    ring
  refine ⟨hbS, ?_, hfS, ?_⟩
  · rw [hbT, ← hbw]; exact hW
  · rw [hfT, ← hfw]; exact hW

/-- Derivative of the truncated exponential series `∑_{k<n+1} (cs)^k/k! a_k`. -/
theorem hasDerivAt_trunc_expSeries (a : ℕ → ℝ) (c t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range (n + 1), (c * s) ^ k / (k ! : ℝ) * a k)
      (c * ∑ k ∈ Finset.range n, (c * t) ^ k / (k ! : ℝ) * a (k + 1)) t := by
  have hk : ∀ k, HasDerivAt (fun s => (c * s) ^ k / (k ! : ℝ) * a k)
      ((k : ℝ) * (c * t) ^ (k - 1) * c / (k ! : ℝ) * a k) t := by
    intro k
    have h1 : HasDerivAt (fun y => c * y) c t := by
      convert (hasDerivAt_id t).const_mul c using 1 <;> simp
    exact ((h1.pow k).div_const (k ! : ℝ)).mul_const (a k)
  have hs := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun k _ => hk k)
  convert hs using 1
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  apply Finset.sum_congr rfl; intro k _
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- Generic comparison behind the minimality of the Kolmogorov solution: any nonnegative
solution `R` of `R' = c (M R − R)`, `R_0 = I`, dominates every truncation of
`∑ (ct)^k/k! a_k` where `a_{k+1} = M a_k`, `a_0 = I`, after multiplication by `e^{ct}`. -/
theorem ctmc_minimal_generic {c : ℝ} (hc : 0 < c) (M : E → E → ℝ) (hM : ∀ x z, 0 ≤ M x z)
    (a : ℕ → E → E → ℝ) (ha0 : ∀ x y, a 0 x y = if x = y then 1 else 0)
    (haS : ∀ k x y, Summable (fun z => M x z * a k z y))
    (haR : ∀ k x y, a (k + 1) x y = ∑' z, M x z * a k z y)
    (R : ℝ → E → E → ℝ) (hR0 : ∀ x y, R 0 x y = if x = y then 1 else 0)
    (hRnn : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ R t x y)
    (hRS : ∀ t, 0 ≤ t → ∀ x y, Summable (fun z => M x z * R t z y))
    (hRd : ∀ t, 0 ≤ t → ∀ x y, HasDerivWithinAt (fun s => R s x y)
        (c * ∑' z, M x z * R t z y - c * R t x y) (Ici 0) t) :
    ∀ n t, 0 ≤ t → ∀ x y,
      ∑ k ∈ Finset.range n, (c * t) ^ k / (k ! : ℝ) * a k x y ≤ Real.exp (c * t) * R t x y := by
  intro n
  induction n with
  | zero =>
    intro t ht x y
    simpa using mul_nonneg (Real.exp_pos _).le (hRnn t ht x y)
  | succ n ih =>
    intro t ht x y
    let L : ℝ → E → E → ℝ := fun s z w => ∑ k ∈ Finset.range n, (c * s) ^ k / (k ! : ℝ) * a k z w
    let D : ℝ → ℝ := fun s => Real.exp (c * s) * R s x y -
      ∑ k ∈ Finset.range (n + 1), (c * s) ^ k / (k ! : ℝ) * a k x y
    have hLS : ∀ s z w, Summable (fun u => M z u * L s u w) := by
      intro s z w
      have : (fun u => M z u * L s u w) =
          fun u => ∑ k ∈ Finset.range n, (c * s) ^ k / (k ! : ℝ) * (M z u * a k u w) := by
        funext u; simp only [L, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this]
      exact summable_sum fun k _ => (haS k z w).mul_left _
    have hLT : ∀ s, ∑ k ∈ Finset.range n, (c * s) ^ k / (k ! : ℝ) * a (k + 1) x y =
        ∑' u, M x u * L s u y := by
      intro s
      have : (fun u => M x u * L s u y) =
          fun u => ∑ k ∈ Finset.range n, (c * s) ^ k / (k ! : ℝ) * (M x u * a k u y) := by
        funext u; simp only [L, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this, Summable.tsum_finsetSum (fun k _ => (haS k x y).mul_left _)]
      apply Finset.sum_congr rfl; intro k _
      rw [tsum_mul_left, haR]
    have hDd : ∀ s, 0 ≤ s → HasDerivWithinAt D
        (c * ∑' u, M x u * (Real.exp (c * s) * R s u y - L s u y)) (Ici 0) s := by
      intro s hs
      have he : HasDerivAt (fun y => Real.exp (c * y)) (Real.exp (c * s) * c) s := by
        have : HasDerivAt (fun y => c * y) c s := by
          convert (hasDerivAt_id s).const_mul c using 1 <;> simp
        exact this.exp
      have hS := he.hasDerivWithinAt.mul (hRd s hs x y)
      have hT := (hasDerivAt_trunc_expSeries (fun k => a k x y) c s n).hasDerivWithinAt
        (s := Ici 0)
      convert hS.sub hT using 1
      have hs1 : Summable (fun u => M x u * (Real.exp (c * s) * R s u y)) := by
        have : (fun u => M x u * (Real.exp (c * s) * R s u y)) =
            fun u => Real.exp (c * s) * (M x u * R s u y) := by funext u; ring
        rw [this]; exact (hRS s hs x y).mul_left _
      have : (fun u => M x u * (Real.exp (c * s) * R s u y - L s u y)) =
          fun u => M x u * (Real.exp (c * s) * R s u y) - M x u * L s u y := by
        funext u; ring
      rw [this, hs1.tsum_sub (hLS s x y), ← hLT s]
      have : (fun u => M x u * (Real.exp (c * s) * R s u y)) =
          fun u => Real.exp (c * s) * (M x u * R s u y) := by funext u; ring
      rw [this, tsum_mul_left]
      ring
    have hD0 : D 0 = 0 := by
      simp only [D, mul_zero, Real.exp_zero, one_mul, hR0]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ha0]
      rw [Finset.sum_eq_zero (fun k _ => by simp)]
      ring
    have hmono : MonotoneOn D (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      · intro s hs; exact (hDd s hs).continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs ⊢
        exact (hDd s (le_of_lt hs)).mono Ioi_subset_Ici_self
      · intro s hs
        rw [interior_Ici] at hs
        apply mul_nonneg hc.le
        apply tsum_nonneg; intro u
        exact mul_nonneg (hM x u) (sub_nonneg.mpr (ih s (le_of_lt hs) u y))
    have := hmono (Set.mem_Ici.mpr (le_refl (0:ℝ))) ht ht
    rw [hD0] at this
    simp only [D] at this
    linarith

theorem genQ_row_sum {c : ℝ} (hc : 0 < c) (M Q : E → E → ℝ)
    (hQ : ∀ x y, Q x y = c * (M x y - if x = y then 1 else 0)) (x : E) (f : E → ℝ)
    (hs : Summable (fun z => Q x z * f z)) :
    Summable (fun z => M x z * f z) ∧
      ∑' z, Q x z * f z = c * ∑' z, M x z * f z - c * f x := by
  have hd : Summable (fun z => (if x = z then (1:ℝ) else 0) * f z) ∧
      ∑' z, (if x = z then (1:ℝ) else 0) * f z = f x := by
    have h : (fun z => (if x = z then (1:ℝ) else 0) * f z) = fun z => if z = x then f x else 0 := by
      funext z; by_cases h : x = z
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h]
    exact ⟨summable_of_ne_finset_zero (s := {x}) (fun z hz => by simp at hz; simp [hz]),
      tsum_ite_eq x (fun _ => f x)⟩
  have heq : (fun z => M x z * f z) =
      fun z => c⁻¹ * (Q x z * f z) + (if x = z then (1:ℝ) else 0) * f z := by
    funext z; rw [hQ]; field_simp; ring
  have hMs : Summable (fun z => M x z * f z) := by rw [heq]; exact (hs.mul_left _).add hd.1
  refine ⟨hMs, ?_⟩
  rw [heq, (hs.mul_left _).tsum_add hd.1, tsum_mul_left, hd.2]
  field_simp; ring

theorem genQ_col_sum {c : ℝ} (hc : 0 < c) (M Q : E → E → ℝ)
    (hQ : ∀ x y, Q x y = c * (M x y - if x = y then 1 else 0)) (y : E) (f : E → ℝ)
    (hs : Summable (fun z => f z * Q z y)) :
    Summable (fun z => f z * M z y) ∧
      ∑' z, f z * Q z y = c * ∑' z, f z * M z y - c * f y := by
  have hd : Summable (fun z => f z * (if z = y then (1:ℝ) else 0)) ∧
      ∑' z, f z * (if z = y then (1:ℝ) else 0) = f y := by
    have h : (fun z => f z * (if z = y then (1:ℝ) else 0)) = fun z => if z = y then f y else 0 := by
      funext z; by_cases h : z = y
      · subst h; simp
      · simp [h]
    rw [h]
    exact ⟨summable_of_ne_finset_zero (s := {y}) (fun z hz => by simp at hz; simp [hz]),
      tsum_ite_eq y (fun _ => f y)⟩
  have heq : (fun z => f z * M z y) =
      fun z => c⁻¹ * (f z * Q z y) + f z * (if z = y then (1:ℝ) else 0) := by
    funext z; rw [hQ]; field_simp; ring
  have hMs : Summable (fun z => f z * M z y) := by rw [heq]; exact (hs.mul_left _).add hd.1
  refine ⟨hMs, ?_⟩
  rw [heq, (hs.mul_left _).tsum_add hd.1, tsum_mul_left, hd.2]
  field_simp; ring

theorem ctmcUnifReal_eq_exp_mul (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {c t : ℝ}
    (hct : 0 ≤ c * t) (x y : E) :
    Real.exp (c * t) * ctmcUnifReal K c t x y =
      ∑' k, (c * t) ^ k / (k ! : ℝ) * (countableKernelPower K k x y).toReal := by
  rw [ctmcUnifReal_eq_tsum K hK hct, ctmcUnifWeight_series_eq, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]
  apply tsum_congr; intro k; ring

/-- Minimality: the uniformized kernel is below every nonnegative solution of the backward
equation, and below every nonnegative solution of the forward equation (with `R_0 = I`). -/
theorem ctmcUnif_minimal (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {c : ℝ} (hc : 0 < c)
    (Q : E → E → ℝ) (hQ : ∀ x y, Q x y = c * ((K x y).toReal - if x = y then 1 else 0))
    (R : ℝ → E → E → ℝ) (hR0 : ∀ x y, R 0 x y = if x = y then 1 else 0)
    (hRnn : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ R t x y) :
    ((∀ t, 0 ≤ t → ∀ x y, Summable (fun z => Q x z * R t z y) ∧
        HasDerivWithinAt (fun s => R s x y) (∑' z, Q x z * R t z y) (Ici 0) t) →
      ∀ t, 0 ≤ t → ∀ x y, ctmcUnifReal K c t x y ≤ R t x y) ∧
    ((∀ t, 0 ≤ t → ∀ x y, Summable (fun z => R t x z * Q z y) ∧
        HasDerivWithinAt (fun s => R s x y) (∑' z, R t x z * Q z y) (Ici 0) t) →
      ∀ t, 0 ≤ t → ∀ x y, ctmcUnifReal K c t x y ≤ R t x y) := by
  let M : E → E → ℝ := fun x y => (K x y).toReal
  let a : ℕ → E → E → ℝ := fun k x y => (countableKernelPower K k x y).toReal
  have hKf : ∀ z y, K z y ≠ ∞ := fun z y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hK z) ▸ ENNReal.le_tsum y)
  have hM0 : ∀ x z, 0 ≤ M x z := fun _ _ => ENNReal.toReal_nonneg
  have hM1 : ∀ x z, M x z ≤ 1 := fun x z => ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one, ← hK x]; exact ENNReal.le_tsum z)
  have hMs : ∀ x, Summable (fun z => M x z) := fun x =>
    ENNReal.summable_toReal (by rw [hK x]; exact ENNReal.one_ne_top)
  have ha0' : ∀ k x y, 0 ≤ a k x y := fun _ _ _ => ENNReal.toReal_nonneg
  have ha1 : ∀ k x y, a k x y ≤ 1 := fun k x y =>
    (abs_le.mp (countableKernelPower_toReal_le_one K hK k x y)).2
  have has : ∀ k x, Summable (fun z => a k x z) := fun k x =>
    ENNReal.summable_toReal (by rw [countableKernelPower_row_sum K hK k x]; exact ENNReal.one_ne_top)
  have ha0 : ∀ x y, a 0 x y = if x = y then 1 else 0 := by
    intro x y; simp only [a, countableKernelPower]; split_ifs <;> simp
  have hQ' : ∀ x y, Q x y = c * (M x y - if x = y then 1 else 0) := hQ
  have hfinal : ∀ t, 0 ≤ t → ∀ x y,
      (∀ n, ∑ k ∈ Finset.range n, (c * t) ^ k / (k ! : ℝ) * a k x y ≤ Real.exp (c * t) * R t x y) →
      ctmcUnifReal K c t x y ≤ R t x y := by
    intro t ht x y hn
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hle := Real.tsum_le_of_sum_range_le (fun k => mul_nonneg (by positivity) (ha0' k x y)) hn
    rw [← ctmcUnifReal_eq_exp_mul K hK hct] at hle
    exact le_of_mul_le_mul_left hle (Real.exp_pos _)
  constructor
  · intro hsol t ht x y
    apply hfinal t ht x y
    intro n
    refine ctmc_minimal_generic hc M hM0 a ha0 ?_ ?_ R hR0 hRnn ?_ ?_ n t ht x y
    · intro k x y
      exact Summable.of_nonneg_of_le (fun z => mul_nonneg (hM0 x z) (ha0' k z y))
        (fun z => by simpa using mul_le_mul_of_nonneg_left (ha1 k z y) (hM0 x z)) (hMs x)
    · intro k x y
      simp only [a, M]
      rw [countableKernelPower_succ_left, ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top
        (hKf x z) (countableKernelPower_ne_top K hK k z y))]
      apply tsum_congr; intro z; rw [ENNReal.toReal_mul]
    · intro t ht x y
      exact (genQ_row_sum hc M Q hQ' x (fun z => R t z y) (hsol t ht x y).1).1
    · intro t ht x y
      have h := (genQ_row_sum hc M Q hQ' x (fun z => R t z y) (hsol t ht x y).1).2
      rw [← h]; exact (hsol t ht x y).2
  · intro hsol t ht x y
    apply hfinal t ht x y
    intro n
    have := ctmc_minimal_generic hc (fun x z => M z x) (fun x z => hM0 z x)
      (fun k x y => a k y x) (fun x y => by rw [ha0]; split_ifs <;> simp_all)
      ?_ ?_ (fun t x y => R t y x) (fun x y => by rw [hR0]; split_ifs <;> simp_all) (fun t ht x y => hRnn t ht y x) ?_ ?_ n t ht y x
    · exact this
    · intro k x y
      refine Summable.of_nonneg_of_le (fun z => mul_nonneg (hM0 z x) (ha0' k y z))
        (fun z => ?_) (has k y)
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hM1 z x) (ha0' k y z)
    · intro k x y
      simp only [a, M]
      change (countableKernelComp (countableKernelPower K k) K y x).toReal = _
      unfold countableKernelComp
      rw [ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top
        (countableKernelPower_ne_top K hK k y z) (hKf z x))]
      apply tsum_congr; intro z; rw [ENNReal.toReal_mul, mul_comm]
    · intro t ht x y
      have h := (genQ_col_sum hc M Q hQ' x (fun z => R t y z) (hsol t ht y x).1).1
      simpa [mul_comm] using h
    · intro t ht x y
      have h := (genQ_col_sum hc M Q hQ' x (fun z => R t y z) (hsol t ht y x).1).2
      have hc' : (∑' z, M z x * R t y z) = ∑' z, R t y z * M z x := by
        apply tsum_congr; intro z; ring
      rw [hc', ← h]; exact (hsol t ht y x).2

section Finite
variable {F : Type*} [Fintype F]

theorem matrix_pow_entry_eq_kernelPower (K : F → F → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (n : ℕ)
    (x y : F) :
    ((Matrix.of fun a b => (K a b).toReal) ^ n) x y = (countableKernelPower K n x y).toReal := by
  have hKf : ∀ z y, K z y ≠ ∞ := fun z y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hK z) ▸ ENNReal.le_tsum y)
  induction n generalizing y with
  | zero =>
    simp only [pow_zero, countableKernelPower, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    have hr : (countableKernelPower K (n + 1) x y).toReal =
        ∑ z, (countableKernelPower K n x z).toReal * (K z y).toReal := by
      change (∑' z, countableKernelPower K n x z * K z y).toReal = _
      rw [tsum_fintype, ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top
        (countableKernelPower_ne_top K hK n x z) (hKf z y))]
      simp only [ENNReal.toReal_mul]
    rw [hr, pow_succ, Matrix.mul_apply]
    simp only [ih, Matrix.of_apply]

/-- Finite state space: the uniformized kernel is the matrix exponential `e^{tQ}`. -/
theorem ctmcUnifReal_eq_matrix_exp (K : F → F → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) {c : ℝ}
    (hc : 0 < c) (Q : Matrix F F ℝ)
    (hQ : ∀ x y, Q x y = c * ((K x y).toReal - if x = y then 1 else 0))
    {t : ℝ} (ht : 0 ≤ t) (x y : F) :
    ctmcUnifReal K c t x y = NormedSpace.exp (t • Q) x y := by
  set Mh : Matrix F F ℝ := Matrix.of fun a b => (K a b).toReal
  have hsplit : t • Q = (c * t) • Mh + (-(c * t)) • (1 : Matrix F F ℝ) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hQ, Mh, Matrix.of_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hcomm : Commute ((c * t) • Mh) ((-(c * t)) • (1 : Matrix F F ℝ)) :=
    ((Commute.one_right Mh).smul_right _).smul_left _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  -- exponential of the scalar part
  have hB : NormedSpace.exp ((-(c * t)) • (1 : Matrix F F ℝ)) =
      Real.exp (-(c * t)) • (1 : Matrix F F ℝ) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    simp only [smul_pow, one_pow, smul_smul]
    rw [Summable.tsum_smul_const]
    · congr 1
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      apply tsum_congr; intro n; simp [smul_eq_mul]
    · refine (Real.summable_pow_div_factorial (-(c * t))).congr fun n => ?_
      simp [div_eq_mul_inv, mul_comm]
  rw [hB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  -- exponential of the kernel part, entrywise
  have hsum : Summable (fun n : ℕ => ((n ! : ℝ)⁻¹) • ((c * t) • Mh) ^ n) := by
    refine Pi.summable.mpr fun a => Pi.summable.mpr fun b => ?_
    refine Summable.of_norm_bounded (g := fun n : ℕ => |c * t| ^ n / (n ! : ℝ))
      (Real.summable_pow_div_factorial _) fun n => ?_
    change ‖((n ! : ℝ)⁻¹ • ((c * t) • Mh) ^ n) a b‖ ≤ _
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, matrix_pow_entry_eq_kernelPower K hK,
      smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_inv, Nat.abs_cast]
    have h1 := countableKernelPower_toReal_le_one K hK n a b
    have hf : (0:ℝ) < n ! := by positivity
    rw [div_eq_inv_mul]
    calc (n ! : ℝ)⁻¹ * (|c * t| ^ n * |(countableKernelPower K n a b).toReal|)
        ≤ (n ! : ℝ)⁻¹ * (|c * t| ^ n * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = _ := by ring
  have happ : ∀ (g : ℕ → Matrix F F ℝ), Summable g → (∑' n, g n) x y = ∑' n, g n x y := by
    intro g hg
    have h1 : (∑' n, g n) x = ∑' n, g n x := Pi.tsum_apply hg
    rw [h1]; exact Pi.tsum_apply (Pi.summable.mp hg x)
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [happ _ hsum]
  rw [ctmcUnifReal_eq_tsum K hK (mul_nonneg hc.le ht), ctmcUnifWeight_series_eq]
  congr 1
  apply tsum_congr; intro n
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, matrix_pow_entry_eq_kernelPower K hK,
    smul_eq_mul, smul_eq_mul]
  ring

end Finite

section Probability
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  [MeasurableSingletonClass E]
open SourceCtmcOriginalConstruction

theorem ctmc_path_measurable_full (C : SourceCtmcOriginalConstruction Ω E) : Measurable C.path :=
  measurable_pi_iff.mpr fun t => C.path_measurable t

/-- The transition kernel is a function of the path law only. -/
theorem ctmc_transitionKernel_eq_of_path_law (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E)
    (h : C.chain.measure.map C.path = D.chain.measure.map D.path) (t : ℝ≥0) (x y : E) :
    C.transitionKernel t x y = D.transitionKernel t x y := by
  have hA : MeasurableSet {f : ℝ≥0 → E | f 0 = x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply 0)
  have hB : MeasurableSet {f : ℝ≥0 → E | f t = y} :=
    (measurableSet_singleton y).preimage (measurable_pi_apply t)
  have key : ∀ (F : SourceCtmcOriginalConstruction Ω E) (G : SourceCtmcOriginalConstruction Ω' E),
      F.chain.measure.map F.path = G.chain.measure.map G.path → ∀ S : Set (ℝ≥0 → E),
      MeasurableSet S → F.chain.measure (F.path ⁻¹' S) = G.chain.measure (G.path ⁻¹' S) := by
    intro F G hFG S hS
    rw [← Measure.map_apply (ctmc_path_measurable_full F) hS,
      ← Measure.map_apply (ctmc_path_measurable_full G) hS, hFG]
  unfold transitionKernel
  have hmC : MeasurableSet {ω | C.path ω 0 = x} :=
    (measurableSet_singleton x).preimage (C.path_measurable 0)
  have hmD : MeasurableSet {ω | D.path ω 0 = x} :=
    (measurableSet_singleton x).preimage (D.path_measurable 0)
  rw [cond_apply hmC, cond_apply hmD]
  have e1 : C.chain.measure {ω | C.path ω 0 = x} = D.chain.measure {ω | D.path ω 0 = x} :=
    key C D h _ hA
  have e2 : C.chain.measure ({ω | C.path ω 0 = x} ∩ {ω | C.path ω t = y}) =
      D.chain.measure ({ω | D.path ω 0 = x} ∩ {ω | D.path ω t = y}) :=
    key C D h _ (hA.inter hB)
  rw [e1, e2]

/-- Constant-rate construction: the transition kernel is the uniformized kernel. -/
theorem ctmc_constant_rate_transitionKernel (D : SourceCtmcOriginalConstruction Ω E) (c : ℝ)
    (hconst : ∀ x, D.rate x = c) (t : ℝ≥0) (x y : E) (hx : D.chain.initialLaw x ≠ 0) :
    D.transitionKernel t x y = ctmcUnifKernel D.chain.transition (c * t) x y := by
  letI := D.chain.probability
  have hc : 0 < c := hconst (Classical.choice (sourceCtmcOriginalConstruction_state_nonempty D)) ▸
    D.rate_pos _
  obtain ⟨hWk, hiW, -, -, hZN, hpath, -, -⟩ := source_gen_constant_rate_example D c hconst
  set μ := D.chain.measure
  have hWm : ∀ k, Measurable (fun ω => sourceGenWaits D ω k) := fun k =>
    sourceCtmcWait_measurable _ (ProSto.Markov.sourceMarkovProcess_coordinate_measurable D.chain)
      D.waits D.measurable_waits k
  -- law of N_t
  have hN : ∀ n : ℕ, μ {ω | sourceGenCount D ω t = n} =
      ENNReal.ofReal (ctmcUnifWeight (c * t) n) := by
    intro n
    have hlaw := sourcePoisson_count_has_poisson_law μ (fun k ω => sourceGenWaits D ω k) hWm c hc
      hWk hiW t (NNReal.coe_nonneg t)
    have hm : Measurable (fun ω => sourcePoissonCount (fun i => sourceGenWaits D ω i) t) :=
      (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr hWm)
    have := congrArg (fun ν => ν {n}) hlaw.map_eq
    rw [Measure.map_apply hm (measurableSet_singleton n)] at this
    have h3 := this.trans (poissonMeasure_singleton (⟨c * t, by positivity⟩ : ℝ≥0) n)
    change μ {ω | sourcePoissonCount (fun i => sourceGenWaits D ω i) t = n} = _
    rw [show {ω | sourcePoissonCount (fun i => sourceGenWaits D ω i) t = n} =
      (fun ω => sourcePoissonCount (fun i => sourceGenWaits D ω i) t) ⁻¹' {n} from rfl, h3]
    congr 1
  -- joint law
  have hjoint : μ ({ω | D.path ω 0 = x} ∩ {ω | D.path ω t = y}) =
      D.chain.initialLaw x * ctmcUnifKernel D.chain.transition (c * t) x y := by
    have hae : ({ω | D.path ω 0 = x} ∩ {ω | D.path ω t = y} : Set Ω) =ᵐ[μ]
        ({ω | D.chain.trajectory ω 0 = x} ∩ {ω | D.path ω t = y} : Set Ω) := by
      filter_upwards [D.path_zero_ae] with ω hω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hω]
    rw [measure_congr hae]
    have hU : ({ω | D.chain.trajectory ω 0 = x} ∩ {ω | D.path ω t = y} : Set Ω) =
        ⋃ n : ℕ, (D.chain.trajectory ⁻¹' {z | z 0 = x ∧ z n = y}) ∩
          (sourceGenCount D) ⁻¹' {f | f t = n} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, hpath]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨_, ⟨h0, h1⟩, rfl⟩
      · rintro ⟨n, ⟨h0, h1⟩, hn⟩; rw [← hn] at h1; exact ⟨h0, h1⟩
    have hmZ : ∀ n : ℕ, MeasurableSet {z : ℕ → E | z 0 = x ∧ z n = y} := fun n =>
      ((measurableSet_singleton x).preimage (measurable_pi_apply 0)).inter
        ((measurableSet_singleton y).preimage (measurable_pi_apply n))
    have hmN : ∀ n : ℕ, MeasurableSet {f : ℝ → ℕ | f t = n} := fun n =>
      (measurableSet_singleton n).preimage (measurable_pi_apply (t : ℝ))
    have hNm : Measurable (sourceGenCount D) :=
      measurable_pi_iff.mpr fun s => (measurable_sourcePoissonCount s).comp (measurable_pi_iff.mpr hWm)
    rw [hU, measure_iUnion]
    · simp_rw [hZN.measure_inter_preimage_eq_mul _ _ (hmZ _) (hmN _)]
      have hZ : ∀ n : ℕ, μ (D.chain.trajectory ⁻¹' {z | z 0 = x ∧ z n = y}) =
          D.chain.initialLaw x * countableKernelPower D.chain.transition n x y := fun n =>
        ProSto.Markov.sourceMarkovProcess_initial_final_joint D.chain n x y
      simp_rw [hZ]
      have hN' : ∀ n : ℕ, μ (sourceGenCount D ⁻¹' {f | f t = n}) =
          ENNReal.ofReal (ctmcUnifWeight (c * t) n) := hN
      simp_rw [hN']
      unfold ctmcUnifKernel
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr; intro n; ring
    · intro i j hij
      refine Set.disjoint_left.2 fun ω hi hj => hij ?_
      have := hi.2.symm.trans hj.2
      exact_mod_cast this
    · intro n
      exact (D.chain.measurable_trajectory (hmZ n)).inter (hNm (hmN n))
  have hfin : D.chain.initialLaw x ≠ ∞ := by
    rw [← D.chain.initial_atom x]; exact measure_ne_top _ _
  have h2 := D.joint_eq t x y
  rw [hjoint] at h2
  exact ((ENNReal.mul_right_inj hx hfin).mp h2).symm

/-- The harmonized (uniformized) construction exists on the canonical product space,
for every conservative `Q` with exit rates bounded by `c > 0` and every initial law. -/
theorem ctmc_harmonized_construction_exists (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ x, -Q x x ≤ c) (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) :
    ∃ D : SourceCtmcOriginalConstruction ((ℕ → E) × (E × ℕ → ℝ)) E,
      (∀ x, D.rate x = c) ∧
      (∀ x y, D.chain.transition x y = ENNReal.ofReal (sourceHarmonizedKernel Q c x y)) ∧
      D.chain.initialLaw = ν := by
  have hd := sourceQ_conservative_diag_nonpos Q hoff hrow
  have hnn : ∀ x y, 0 ≤ sourceHarmonizedKernel Q c x y := by
    intro x y
    unfold sourceHarmonizedKernel
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      have : -Q x x / c ≤ 1 := (div_le_one hc).mpr (hcQ x)
      have : Q x x / c = -(-Q x x / c) := by ring
      linarith
    · simp only [hxy, ↓reduceIte, zero_add]; exact div_nonneg (hoff x y hxy) hc.le
  have hsum : ∀ x, HasSum (sourceHarmonizedKernel Q c x) 1 := by
    intro x
    have h := (hasSum_ite_eq x (1 : ℝ)).add ((hrow x).div_const c)
    simp only [zero_div, add_zero] at h
    convert h using 1
    funext y
    unfold sourceHarmonizedKernel
    by_cases hy : x = y
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  let K : E → E → ℝ≥0∞ := fun x y => ENNReal.ofReal (sourceHarmonizedKernel Q c x y)
  have hK : ∀ x, ∑' y, K x y = 1 := by
    intro x
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn x) (hsum x).summable, (hsum x).tsum_eq,
      ENNReal.ofReal_one]
  obtain ⟨S, A, hSν, hSK, hAm, hAlaw, hAind, hSA, -⟩ :=
    source_ctmc_construction_from_rate_kernel K hK (fun _ => c) (fun _ => hc) ν hν
  letI := S.probability
  have hnonexp : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞ := by
    have hZ : ∀ k, Measurable (fun ω => S.trajectory ω k) :=
      ProSto.Markov.sourceMarkovProcess_coordinate_measurable S
    have h := (source_ctmc_constant_rate_poissonization S.measure (fun k ω => S.trajectory ω k) hZ
      A hAm c hc hAlaw hAind hSA).2.2.2.2.2.1
    have hm := (source_ctmc_explosion_time_measurable (fun k ω => S.trajectory ω k) hZ A hAm).1
    have hae : ∀ᵐ ω ∂S.measure, sourceCtmcExplosionTime (fun k ω => S.trajectory ω k) A ω = ∞ := by
      rw [ae_iff]
      have hc' : {ω | ¬ sourceCtmcExplosionTime (fun k ω => S.trajectory ω k) A ω = ∞} =
          {ω | sourceCtmcExplosionTime (fun k ω => S.trajectory ω k) A ω = ∞}ᶜ := rfl
      rw [hc']
      exact (prob_compl_eq_zero_iff (hm (measurableSet_singleton ∞))).mpr h
    exact hae
  refine ⟨⟨S, A, hAm, fun _ => c, fun _ => hc, hAlaw, hAind, hSA, hnonexp⟩,
    fun _ => rfl, fun x y => by simp [hSK, K], hSν⟩

/-- Core identification (bounded exit rates): for every construction with generator `Q` and every
state `x` charged by its initial law, `P_t(x,·)` is the uniformized kernel. -/
theorem ctmc_transitionKernel_eq_unif (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ x, -Q x x ≤ c) (G : SourceCtmcOriginalConstruction Ω E) (hG : G.generator = Q)
    (x : E) (hx : G.chain.initialLaw x ≠ 0) (t : ℝ≥0) (y : E) :
    G.transitionKernel t x y =
      ctmcUnifKernel (fun a b => ENNReal.ofReal (sourceHarmonizedKernel Q c a b)) (c * t) x y := by
  obtain ⟨D, hDr, hDK, hDν⟩ := ctmc_harmonized_construction_exists Q hoff hrow hc hcQ
    G.chain.initialLaw G.chain.initialLaw_sum
  have hlaw := (source_harmonized_path_law Q hoff hrow G D hG c hc hDr hDK hDν.symm hcQ).2
  rw [ctmc_transitionKernel_eq_of_path_law G D hlaw,
    ctmc_constant_rate_transitionKernel D c hDr t x y (by rw [hDν]; exact hx)]
  congr 1
  funext a b
  exact hDK a b

theorem ctmc_exit_rate_bound (Q : E → E → ℝ) (hB : BddAbove (range fun x => -Q x x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, -Q x x ≤ c := by
  obtain ⟨b, hb⟩ := hB
  exact ⟨max b 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x => (hb ⟨x, rfl⟩).trans (le_max_left _ _)⟩

theorem ctmc_harmonized_generator (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ x, -Q x x ≤ c) (x y : E) :
    Q x y = c * ((ENNReal.ofReal (sourceHarmonizedKernel Q c x y)).toReal -
      if x = y then 1 else 0) := by
  have hd := sourceQ_conservative_diag_nonpos Q hoff hrow
  have hnn : 0 ≤ sourceHarmonizedKernel Q c x y := by
    unfold sourceHarmonizedKernel
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      have : -Q x x / c ≤ 1 := (div_le_one hc).mpr (hcQ x)
      have : Q x x / c = -(-Q x x / c) := by ring
      linarith
    · simp only [hxy, ↓reduceIte, zero_add]; exact div_nonneg (hoff x y hxy) hc.le
  rw [ENNReal.toReal_ofReal hnn]
  unfold sourceHarmonizedKernel
  field_simp
  ring

theorem ctmc_harmonized_stochastic (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ x, -Q x x ≤ c) (x : E) :
    ∑' y, ENNReal.ofReal (sourceHarmonizedKernel Q c x y) = 1 := by
  obtain ⟨D, -, hDK, -⟩ := ctmc_harmonized_construction_exists (E := E) Q hoff hrow hc hcQ
    (fun w => if w = x then 1 else 0) (by simp)
  simp_rw [← hDK]
  exact D.chain.transition_row_sum x

/-! ### Source endpoints -/

/-- The actual transition kernel read from a family of constructions `F z` charging the
respective starting states `z`: `P_t(x,y) = ℙ(X_t = y | X_0 = x)` computed in `F x`. -/
def sourceCtmcPointKernel (F : E → SourceCtmcOriginalConstruction Ω' E) (t : ℝ≥0) (x y : E) :
    ℝ≥0∞ :=
  (F x).transitionKernel t x y

/-- Real entries `t ∈ ℝ ↦ P_t(x,y)` (meaningful for `t ≥ 0`). -/
def sourceCtmcPointKernelReal (F : E → SourceCtmcOriginalConstruction Ω' E) (t : ℝ) (x y : E) : ℝ :=
  (sourceCtmcPointKernel F t.toNNReal x y).toReal

theorem ctmc_pointKernel_eq_unif (C : SourceCtmcOriginalConstruction Ω E) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ x, -C.generator x x ≤ c) (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0)
    (t : ℝ≥0) (x y : E) :
    sourceCtmcPointKernel F t x y = ctmcUnifKernel
      (fun a b => ENNReal.ofReal (sourceHarmonizedKernel C.generator c a b)) (c * t) x y := by
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  exact ctmc_transitionKernel_eq_unif C.generator hoff hrow hc hcQ (F x) (hF x) x (hFz x) t y

theorem ctmc_pointKernelReal_eq_unif (C : SourceCtmcOriginalConstruction Ω E) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ x, -C.generator x x ≤ c) (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    sourceCtmcPointKernelReal F t x y = ctmcUnifReal
      (fun a b => ENNReal.ofReal (sourceHarmonizedKernel C.generator c a b)) c t x y := by
  unfold sourceCtmcPointKernelReal ctmcUnifReal
  rw [ctmc_pointKernel_eq_unif C hc hcQ F hF hFz, Real.coe_toNNReal t ht]

/-- Point-start families exist (bounded exit rates): for each `z` a construction with
generator `Q` and initial law `δ_z`, on the canonical product space. -/
theorem source_ctmc_point_start_family (C : SourceCtmcOriginalConstruction Ω E)
    (hB : BddAbove (range fun x => -C.generator x x)) :
    ∃ F : E → SourceCtmcOriginalConstruction ((ℕ → E) × (E × ℕ → ℝ)) E,
      ∀ z, (F z).generator = C.generator ∧
        (F z).chain.initialLaw = fun w => if w = z then 1 else 0 := by
  obtain ⟨c, hc, hcQ⟩ := ctmc_exit_rate_bound C.generator hB
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  choose F hFr hFK hFν using fun z : E => ctmc_harmonized_construction_exists C.generator hoff
    hrow hc hcQ (fun w => if w = z then 1 else 0) (by simp)
  refine ⟨F, fun z => ⟨?_, hFν z⟩⟩
  funext x y
  have hh := ctmc_harmonized_generator C.generator hoff hrow hc hcQ x y
  show sourceCtmcGenerator (F z).rate (F z).chain.transition x y = C.generator x y
  unfold sourceCtmcGenerator
  rw [hFK, hFr, hh]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

section Endpoints
variable {Ω'' : Type*} [MeasurableSpace Ω'']

/-- The kernel is intrinsic (bounded exit rates): every construction `G` with the same generator
gives, at every state `x` charged by its initial law, the same `P_t(x,·)` as the family. In
particular `C.transitionKernel t x y = P_t(x,y)` for `x` charged by `C`. -/
theorem source_ctmc_transition_kernel_intrinsic (C : SourceCtmcOriginalConstruction Ω E)
    (hB : BddAbove (range fun x => -C.generator x x))
    (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0)
    (G : SourceCtmcOriginalConstruction Ω'' E) (hG : G.generator = C.generator)
    (x : E) (hx : G.chain.initialLaw x ≠ 0) (t : ℝ≥0) (y : E) :
    G.transitionKernel t x y = sourceCtmcPointKernel F t x y := by
  obtain ⟨c, hc, hcQ⟩ := ctmc_exit_rate_bound C.generator hB
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  rw [ctmc_pointKernel_eq_unif C hc hcQ F hF hFz,
    ctmc_transitionKernel_eq_unif C.generator hoff hrow hc hcQ G hG x hx t y]

/-- ch-poisson.tex 1892–1900 (bounded exit rates `sup_x −Q(x,x) < ∞`): `(P_t)` is a Markov
semigroup: `P_0 = I`, each row is a probability, and
`P_{t+s}(x,y) = ∑_z P_s(x,z) P_t(z,y) = ∑_z P_t(x,z) P_s(z,y)`; the same holds with the
actual kernel of `C` in the first factor at states charged by `C`. -/
theorem source_ctmc_markov_semigroup_bounded (C : SourceCtmcOriginalConstruction Ω E)
    (hB : BddAbove (range fun x => -C.generator x x))
    (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0) :
    (∀ x y, sourceCtmcPointKernel F 0 x y = if x = y then 1 else 0) ∧
    (∀ t x, ∑' y, sourceCtmcPointKernel F t x y = 1) ∧
    (∀ s t x y, sourceCtmcPointKernel F (t + s) x y =
        ∑' z, sourceCtmcPointKernel F s x z * sourceCtmcPointKernel F t z y ∧
      sourceCtmcPointKernel F (t + s) x y =
        ∑' z, sourceCtmcPointKernel F t x z * sourceCtmcPointKernel F s z y) ∧
    (∀ s t x y, C.chain.initialLaw x ≠ 0 → C.transitionKernel (t + s) x y =
        ∑' z, C.transitionKernel s x z * sourceCtmcPointKernel F t z y) := by
  obtain ⟨c, hc, hcQ⟩ := ctmc_exit_rate_bound C.generator hB
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  set K : E → E → ℝ≥0∞ := fun a b => ENNReal.ofReal (sourceHarmonizedKernel C.generator c a b)
  have hK : ∀ x, ∑' y, K x y = 1 := ctmc_harmonized_stochastic C.generator hoff hrow hc hcQ
  have hP := ctmc_pointKernel_eq_unif C hc hcQ F hF hFz
  have hCK : ∀ (s t : ℝ≥0) x y, sourceCtmcPointKernel F (t + s) x y =
      ∑' z, sourceCtmcPointKernel F s x z * sourceCtmcPointKernel F t z y := by
    intro s t x y
    simp_rw [hP]
    rw [show c * ((t + s : ℝ≥0) : ℝ) = c * s + c * t by push_cast; ring]
    exact ctmcUnifKernel_add K (mul_nonneg hc.le s.2) (mul_nonneg hc.le t.2) x y
  refine ⟨fun x y => ?_, fun t x => ?_, fun s t x y => ⟨hCK s t x y, ?_⟩, fun s t x y hx => ?_⟩
  · rw [hP]; simp only [NNReal.coe_zero, mul_zero]; exact ctmcUnifKernel_zero K x y
  · simp_rw [hP]; exact ctmcUnifKernel_row_sum K hK (mul_nonneg hc.le t.2) x
  · rw [add_comm]; exact hCK t s x y
  · rw [source_ctmc_transition_kernel_intrinsic C hB F hF hFz C rfl x hx, hCK]
    apply tsum_congr; intro z
    rw [source_ctmc_transition_kernel_intrinsic C hB F hF hFz C rfl x hx]

/-- ch-poisson.tex 1901–1908 (bounded exit rates): for all `x,y`, `t ↦ P_t(x,y)` is
differentiable on `ℝ_+` (derivative within `[0,∞)`, i.e. right derivative at `0`, and a genuine
derivative at `t > 0`), and solves the backward equation `d/dt P_t = Q P_t` and the forward
equation `d/dt P_t = P_t Q`, the countable sums being summable. -/
theorem source_ctmc_kolmogorov_bounded (C : SourceCtmcOriginalConstruction Ω E)
    (hB : BddAbove (range fun x => -C.generator x x))
    (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0) :
    ∀ t, 0 ≤ t → ∀ x y,
      Summable (fun z => C.generator x z * sourceCtmcPointKernelReal F t z y) ∧
      HasDerivWithinAt (fun s => sourceCtmcPointKernelReal F s x y)
        (∑' z, C.generator x z * sourceCtmcPointKernelReal F t z y) (Ici 0) t ∧
      Summable (fun z => sourceCtmcPointKernelReal F t x z * C.generator z y) ∧
      HasDerivWithinAt (fun s => sourceCtmcPointKernelReal F s x y)
        (∑' z, sourceCtmcPointKernelReal F t x z * C.generator z y) (Ici 0) t ∧
      (0 < t → HasDerivAt (fun s => sourceCtmcPointKernelReal F s x y)
          (∑' z, C.generator x z * sourceCtmcPointKernelReal F t z y) t ∧
        HasDerivAt (fun s => sourceCtmcPointKernelReal F s x y)
          (∑' z, sourceCtmcPointKernelReal F t x z * C.generator z y) t) := by
  intro t ht x y
  obtain ⟨c, hc, hcQ⟩ := ctmc_exit_rate_bound C.generator hB
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  set K : E → E → ℝ≥0∞ := fun a b => ENNReal.ofReal (sourceHarmonizedKernel C.generator c a b)
  have hK : ∀ x, ∑' y, K x y = 1 := ctmc_harmonized_stochastic C.generator hoff hrow hc hcQ
  have hQ := ctmc_harmonized_generator C.generator hoff hrow hc hcQ
  have hE := fun {s : ℝ} (hs : 0 ≤ s) => ctmc_pointKernelReal_eq_unif C hc hcQ F hF hFz hs
  obtain ⟨h1, h2, h3, h4⟩ := ctmcUnif_kolmogorov K hK hc C.generator hQ ht x y
  have hfun : ∀ s ∈ Ici (0:ℝ), sourceCtmcPointKernelReal F s x y = ctmcUnifReal K c s x y :=
    fun s hs => hE hs x y
  have ht' : ∀ z w, sourceCtmcPointKernelReal F t z w = ctmcUnifReal K c t z w :=
    fun z w => hE ht z w
  simp_rw [ht']
  have h2' : HasDerivWithinAt (fun s => sourceCtmcPointKernelReal F s x y)
      (∑' z, C.generator x z * ctmcUnifReal K c t z y) (Ici 0) t :=
    h2.congr (fun s hs => hfun s hs) (hfun t ht)
  have h4' : HasDerivWithinAt (fun s => sourceCtmcPointKernelReal F s x y)
      (∑' z, ctmcUnifReal K c t x z * C.generator z y) (Ici 0) t :=
    h4.congr (fun s hs => hfun s hs) (hfun t ht)
  refine ⟨h1, h2', h3, h4', fun htp => ⟨h2'.hasDerivAt (Ici_mem_nhds htp),
    h4'.hasDerivAt (Ici_mem_nhds htp)⟩⟩

/-- ch-poisson.tex 1909–1911 (bounded exit rates): `P_0 = I` and
`Q(x,y) = lim_{t→0+} (P_t(x,y) − P_0(x,y))/t`. -/
theorem source_ctmc_generator_right_derivative_bounded (C : SourceCtmcOriginalConstruction Ω E)
    (hB : BddAbove (range fun x => -C.generator x x))
    (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0)
    (x y : E) :
    sourceCtmcPointKernelReal F 0 x y = (if x = y then 1 else 0) ∧
    HasDerivWithinAt (fun s => sourceCtmcPointKernelReal F s x y) (C.generator x y) (Ici 0) 0 ∧
    Tendsto (fun t => (sourceCtmcPointKernelReal F t x y - sourceCtmcPointKernelReal F 0 x y) / t)
      (𝓝[>] 0) (𝓝 (C.generator x y)) := by
  have h0 : ∀ z w, sourceCtmcPointKernelReal F 0 z w = if z = w then 1 else 0 := by
    intro z w
    unfold sourceCtmcPointKernelReal
    rw [Real.toNNReal_zero, (source_ctmc_markov_semigroup_bounded C hB F hF hFz).1 z w]
    split_ifs <;> simp
  obtain ⟨-, hd, -⟩ := source_ctmc_kolmogorov_bounded C hB F hF hFz 0 le_rfl x y
  have hsum : ∑' z, C.generator x z * sourceCtmcPointKernelReal F 0 z y = C.generator x y := by
    simp_rw [h0]
    rw [tsum_eq_single y]
    · simp
    · intro z hz; simp [hz]
  rw [hsum] at hd
  refine ⟨h0 x y, hd, ?_⟩
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [show Ici (0:ℝ) \ {0} = Ioi 0 by ext s; simp [lt_iff_le_and_ne, eq_comm]] at hs
  refine hs.congr' (Eventually.of_forall fun t => ?_)
  simp only [slope_def_field, sub_zero]

/-- ch-poisson.tex 1901–1903 (bounded exit rates), minimality: `P_t` is the minimal
nonnegative solution of each Kolmogorov system: every `R ≥ 0` with `R_0 = I` solving the
backward (resp. forward) equation on `ℝ_+` satisfies `P_t(x,y) ≤ R_t(x,y)`. -/
theorem source_ctmc_kolmogorov_minimal_bounded (C : SourceCtmcOriginalConstruction Ω E)
    (hB : BddAbove (range fun x => -C.generator x x))
    (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0)
    (R : ℝ → E → E → ℝ) (hR0 : ∀ x y, R 0 x y = if x = y then 1 else 0)
    (hRnn : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ R t x y) :
    ((∀ t, 0 ≤ t → ∀ x y, Summable (fun z => C.generator x z * R t z y) ∧
        HasDerivWithinAt (fun s => R s x y) (∑' z, C.generator x z * R t z y) (Ici 0) t) →
      ∀ t, 0 ≤ t → ∀ x y, sourceCtmcPointKernelReal F t x y ≤ R t x y) ∧
    ((∀ t, 0 ≤ t → ∀ x y, Summable (fun z => R t x z * C.generator z y) ∧
        HasDerivWithinAt (fun s => R s x y) (∑' z, R t x z * C.generator z y) (Ici 0) t) →
      ∀ t, 0 ≤ t → ∀ x y, sourceCtmcPointKernelReal F t x y ≤ R t x y) := by
  obtain ⟨c, hc, hcQ⟩ := ctmc_exit_rate_bound C.generator hB
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  set K : E → E → ℝ≥0∞ := fun a b => ENNReal.ofReal (sourceHarmonizedKernel C.generator c a b)
  have hK : ∀ x, ∑' y, K x y = 1 := ctmc_harmonized_stochastic C.generator hoff hrow hc hcQ
  have hQ := ctmc_harmonized_generator C.generator hoff hrow hc hcQ
  obtain ⟨hb, hf⟩ := ctmcUnif_minimal K hK hc C.generator hQ R hR0 hRnn
  refine ⟨fun h t ht x y => ?_, fun h t ht x y => ?_⟩
  · rw [ctmc_pointKernelReal_eq_unif C hc hcQ F hF hFz ht]; exact hb h t ht x y
  · rw [ctmc_pointKernelReal_eq_unif C hc hcQ F hF hFz ht]; exact hf h t ht x y

/-- ch-poisson.tex 1912–1914: if `E` is finite then `P_t = e^{tQ}` (matrix exponential), both
for the point-start kernel and for the actual kernel of `C` at charged states. No rate bound is
assumed (it is automatic for finite `E`). -/
theorem source_ctmc_finite_matrix_exponential [Fintype E] (C : SourceCtmcOriginalConstruction Ω E)
    (F : E → SourceCtmcOriginalConstruction Ω' E)
    (hF : ∀ z, (F z).generator = C.generator) (hFz : ∀ z, (F z).chain.initialLaw z ≠ 0) :
    (∀ t, 0 ≤ t → ∀ x y,
      sourceCtmcPointKernelReal F t x y = NormedSpace.exp (t • Matrix.of C.generator) x y) ∧
    (∀ t : ℝ≥0, ∀ x y, C.chain.initialLaw x ≠ 0 →
      (C.transitionKernel t x y).toReal = NormedSpace.exp ((t : ℝ) • Matrix.of C.generator) x y) := by
  have hB : BddAbove (range fun x => -C.generator x x) := (Set.finite_range _).bddAbove
  obtain ⟨c, hc, hcQ⟩ := ctmc_exit_rate_bound C.generator hB
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  set K : E → E → ℝ≥0∞ := fun a b => ENNReal.ofReal (sourceHarmonizedKernel C.generator c a b)
  have hK : ∀ x, ∑' y, K x y = 1 := ctmc_harmonized_stochastic C.generator hoff hrow hc hcQ
  have hQ := ctmc_harmonized_generator C.generator hoff hrow hc hcQ
  have main : ∀ t, 0 ≤ t → ∀ x y,
      sourceCtmcPointKernelReal F t x y = NormedSpace.exp (t • Matrix.of C.generator) x y := by
    intro t ht x y
    rw [ctmc_pointKernelReal_eq_unif C hc hcQ F hF hFz ht]
    exact ctmcUnifReal_eq_matrix_exp K hK hc (Matrix.of C.generator) hQ ht x y
  refine ⟨main, fun t x y hx => ?_⟩
  rw [← main t t.2 x y]
  unfold sourceCtmcPointKernelReal
  rw [Real.toNNReal_coe, source_ctmc_transition_kernel_intrinsic C hB F hF hFz C rfl x hx]

/-- ch-poisson.tex 1912–1914 for the actual chain alone: if `E` is finite, then for every state
`x` charged by the initial law, `P_t(x,y) = ℙ(X_t = y | X_0 = x) = (e^{tQ})(x,y)`. -/
theorem source_ctmc_finite_matrix_exponential_actual [Fintype E]
    (C : SourceCtmcOriginalConstruction Ω E) (t : ℝ≥0) (x y : E) (hx : C.chain.initialLaw x ≠ 0) :
    (C.transitionKernel t x y).toReal = NormedSpace.exp ((t : ℝ) • Matrix.of C.generator) x y := by
  have hB : BddAbove (range fun x => -C.generator x x) := (Set.finite_range _).bddAbove
  obtain ⟨c, hc, hcQ⟩ := ctmc_exit_rate_bound C.generator hB
  obtain ⟨-, hoff, hrow⟩ := source_gen_generator_properties C
  have hK := ctmc_harmonized_stochastic C.generator hoff hrow hc hcQ
  have hQ := ctmc_harmonized_generator C.generator hoff hrow hc hcQ
  rw [ctmc_transitionKernel_eq_unif C.generator hoff hrow hc hcQ C rfl x hx t y]
  exact ctmcUnifReal_eq_matrix_exp _ hK hc (Matrix.of C.generator) hQ t.2 x y

end Endpoints

end Probability

end ProSto.Poisson
