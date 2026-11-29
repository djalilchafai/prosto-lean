import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import ProSto.Poisson.ExponentialFiniteExpectation
import ProSto.Poisson.ExponentialClockDivergenceProbability

/-!
# Random partial products for exponential clocks

Source: the second implication of `exp-loi-0-1`, `ch-poisson.tex`,
lines 306–312. Course indices start at one; Lean index zero denotes `E₁`.
This file connects the extended total time and the finite partial products,
including their almost-sure order and the strict bound on paths with finite
total time.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson

noncomputable section

private theorem real_exp_partial_product_le_one
    {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω)
    (hE : ∀ i, 0 ≤ E i ω) :
    ∀ n, (∏ i ∈ Finset.range n, Real.exp (-E i ω)) ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ]
      have hfactor : Real.exp (-E n ω) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [hE n]
      calc
        (∏ i ∈ Finset.range n, Real.exp (-E i ω)) * Real.exp (-E n ω) ≤
            ∏ i ∈ Finset.range n, Real.exp (-E i ω) :=
          mul_le_of_le_one_right (by positivity) hfactor
        _ ≤ 1 := ih

/-- The extended nonnegative total time corresponding to the course's
`T∞ = ∑ₙ Eₙ`. -/
def exponentialClockTotal {Ω : Type*} (E : ℕ → Ω → ℝ) : Ω → ℝ≥0∞ :=
  fun ω => ∑' n, ENNReal.ofReal (E n ω)

/-- Complement of the finite partial Laplace product. `range n` contains
the first `n` Lean terms, corresponding to course terms `E₁,…,Eₙ`. -/
def exponentialClockPartialComplement {Ω : Type*} (E : ℕ → Ω → ℝ)
    (n : ℕ) : Ω → ℝ≥0∞ :=
  fun ω => 1 - ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-E i ω))

/-- Exponential laws make every clock nonnegative almost surely; countable
intersection gives the pathwise hypothesis used for all finite partial
products. -/
theorem exponential_clocks_nonnegative_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ) :
    ∀ᵐ ω ∂μ, ∀ n, 0 ≤ E n ω := by
  rw [ae_all_iff]
  exact fun n => exponential_law_nonnegative_ae μ (E n) (rate n) (hLaw n)

/-- Each finite real partial sum is bounded by the extended total time. The
ENNReal representation makes the course's partial-sum/tsum comparison
explicit. -/
theorem exponentialClock_partial_sum_le_total_toReal
    {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ)
    (hE : ∀ i, 0 ≤ E i ω)
    (hT : exponentialClockTotal E ω ≠ ∞) :
    (∑ i ∈ Finset.range n, E i ω) ≤ (exponentialClockTotal E ω).toReal := by
  have hpartial : ENNReal.ofReal (∑ i ∈ Finset.range n, E i ω) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (E i ω) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hE i)]
  have hle : ENNReal.ofReal (∑ i ∈ Finset.range n, E i ω) ≤
      exponentialClockTotal E ω := by
    rw [hpartial, exponentialClockTotal]
    exact ENNReal.sum_le_tsum (Finset.range n)
  exact (ENNReal.ofReal_le_iff_le_toReal hT).mp hle

/-- The finite ENNReal product of exponential terms is the real exponential
of the negative finite sum, on paths where all clocks are nonnegative. -/
theorem exponentialClock_partial_product_eq_exp_sum
    {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ)
    :
    (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-E i ω))) =
      ENNReal.ofReal (Real.exp (-(∑ i ∈ Finset.range n, E i ω))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i hi => (Real.exp_pos _).le)]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_neg_distrib]

/-- On a path with finite total time, all partial complements are bounded by
one fixed constant strictly below one. -/
theorem exponentialClock_partial_complement_strict_bound
    {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω)
    (hE : ∀ i, 0 ≤ E i ω)
    (hT : exponentialClockTotal E ω ≠ ∞) :
    ∃ c : ℝ≥0∞, c < 1 ∧ ∀ n, exponentialClockPartialComplement E n ω ≤ c := by
  let c : ℝ≥0∞ := 1 - ENNReal.ofReal (Real.exp (-(exponentialClockTotal E ω).toReal))
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    apply ENNReal.sub_lt_self (by norm_num) (by norm_num)
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · intro n
    have hsum := exponentialClock_partial_sum_le_total_toReal E ω n hE hT
    have hexp : Real.exp (-(exponentialClockTotal E ω).toReal) ≤
        Real.exp (-(∑ i ∈ Finset.range n, E i ω)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hprod := exponentialClock_partial_product_eq_exp_sum E ω n
    unfold exponentialClockPartialComplement
    rw [hprod]
    dsimp [c]
    apply tsub_le_tsub_left
    exact ENNReal.ofReal_le_ofReal hexp

/-- The complement-valued ENNReal partial product is the `ofReal` image of
the real complement, almost surely. The AE statement records the use of the
course's nonnegative exponential clocks. -/
theorem exponentialClockPartialComplement_eq_ofReal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ) (n : ℕ) :
    exponentialClockPartialComplement E n =ᵐ[μ]
      fun ω => ENNReal.ofReal
        (1 - ∏ i ∈ Finset.range n, Real.exp (-E i ω)) := by
  filter_upwards [exponential_clocks_nonnegative_ae μ E rate hLaw] with ω hω
  unfold exponentialClockPartialComplement
  rw [exponentialClock_partial_product_eq_exp_sum E ω n]
  have hprod_le := real_exp_partial_product_le_one E ω hω n
  have hexp : Real.exp (-(∑ i ∈ Finset.range n, E i ω)) =
      ∏ i ∈ Finset.range n, Real.exp (-E i ω) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_neg_distrib]
  rw [hexp, ENNReal.ofReal_sub 1 (by positivity :
    0 ≤ ∏ i ∈ Finset.range n, Real.exp (-E i ω)), ENNReal.ofReal_one]

/-- The finite partial complement has the expectation obtained from the
independent Laplace product. The real-to-ENNReal conversion is made explicit
using `ofReal_integral_eq_lintegral_ofReal`. -/
theorem exponentialClockPartialComplement_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hrate : ∀ n, 0 < rate n) (hIndep : iIndepFun E μ) (n : ℕ) :
    ∫⁻ ω, exponentialClockPartialComplement E n ω ∂μ =
      1 - ENNReal.ofReal (∏ i ∈ Finset.range n, rate i / (1 + rate i)) := by
  let P : Ω → ℝ := fun ω => ∏ i ∈ Finset.range n, Real.exp (-E i ω)
  let Q : Ω → ℝ≥0∞ := fun ω => ∏ i ∈ Finset.range n,
    ENNReal.ofReal (Real.exp (-E i ω))
  have hE_nonneg := exponential_clocks_nonnegative_ae μ E rate hLaw
  have hPle : ∀ᵐ ω ∂μ, P ω ≤ 1 := by
    filter_upwards [hE_nonneg] with ω hω
    exact real_exp_partial_product_le_one E ω hω n
  have hPnonneg : ∀ᵐ ω ∂μ, 0 ≤ P ω := by
    filter_upwards with ω
    positivity
  have hPmeas : AEMeasurable P μ := by
    dsimp [P]
    exact (Finset.range n).aemeasurable_fun_prod (fun i hi =>
      Real.measurable_exp.comp_aemeasurable
        (measurable_neg.comp_aemeasurable (hLaw i).aemeasurable))
  have hQmeas : AEMeasurable Q μ := by
    dsimp [Q]
    exact (Finset.range n).aemeasurable_fun_prod (fun i hi =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.measurable_exp.comp_aemeasurable
          (measurable_neg.comp_aemeasurable (hLaw i).aemeasurable)))
  have hPint : Integrable P μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hPmeas.aestronglyMeasurable
    filter_upwards [hPnonneg, hPle] with ω hpos hle
    simpa [Real.norm_eq_abs, abs_of_nonneg hpos] using hle
  have hQeq : Q =ᵐ[μ] fun ω => ENNReal.ofReal (P ω) := by
    filter_upwards with ω
    dsimp [Q, P]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i hi => (Real.exp_pos _).le)]
  have hQint : ∫⁻ ω, Q ω ∂μ = ENNReal.ofReal (∫ ω, P ω ∂μ) := by
    rw [lintegral_congr_ae hQeq]
    symm
    exact ofReal_integral_eq_lintegral_ofReal hPint hPnonneg
  have hQfinite : (∫⁻ ω, Q ω ∂μ) ≠ ∞ := by
    rw [hQint]
    exact ENNReal.ofReal_ne_top
  have hQle : Q ≤ᵐ[μ] 1 := by
    filter_upwards [hQeq, hPle] with ω hEq hω
    rw [hEq]
    exact (ENNReal.ofReal_le_ofReal hω).trans_eq (by simp)
  have hAint := lintegral_sub' (f := fun _ : Ω => (1 : ℝ≥0∞)) (g := Q)
    hQmeas hQfinite hQle
  have hIntegralP := independent_exp_transform_rates_partial_product
    μ E rate hLaw hrate hIndep n
  have hAeq : (fun ω => exponentialClockPartialComplement E n ω) =ᵐ[μ]
      fun ω => 1 - Q ω := by
    filter_upwards with ω
    rfl
  calc
    ∫⁻ ω, exponentialClockPartialComplement E n ω ∂μ =
        ∫⁻ ω, 1 - Q ω ∂μ := lintegral_congr_ae hAeq
    _ = ∫⁻ ω, (1 : ℝ≥0∞) ∂μ - ∫⁻ ω, Q ω ∂μ := hAint
    _ = 1 - ENNReal.ofReal (∏ i ∈ Finset.range n, rate i / (1 + rate i)) := by
      rw [lintegral_const, measure_univ, one_mul, hQint]
      rw [show (∫ ω, P ω ∂μ) = ∏ i ∈ Finset.range n, rate i / (1 + rate i) by
        exact hIntegralP]

/-- Divergence of the reciprocal-rate series forces the expectations of the
finite complements to tend to one, by independence and the finite Laplace
product identity. -/
theorem exponentialClockPartialComplement_integral_tendsto_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hrate : ∀ n, 0 < rate n) (hIndep : iIndepFun E μ)
    (hdiv : ¬ Summable (fun n => 1 / rate n)) :
    Filter.Tendsto (fun n => ∫⁻ ω, exponentialClockPartialComplement E n ω ∂μ)
      Filter.atTop (nhds 1) := by
  have hprod := reciprocal_laplace_partial_product_tendsto_zero rate hrate hdiv
  have hsub : Filter.Tendsto
      (fun n => (1 : ℝ) - ∏ i ∈ Finset.range n, rate i / (1 + rate i))
      Filter.atTop (nhds 1) := by
    have hone : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    simpa [sub_zero] using hone.sub hprod
  have hofReal : Filter.Tendsto
      (fun n => ENNReal.ofReal
        ((1 : ℝ) - ∏ i ∈ Finset.range n, rate i / (1 + rate i)))
      Filter.atTop (nhds 1) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    change Filter.Tendsto
      (ENNReal.ofReal ∘ fun n => (1 : ℝ) - ∏ i ∈ Finset.range n,
        rate i / (1 + rate i)) Filter.atTop (nhds 1)
    simpa [ENNReal.ofReal_one] using h
  have hEq : (fun n => ∫⁻ ω, exponentialClockPartialComplement E n ω ∂μ) =
      fun n => ENNReal.ofReal
        ((1 : ℝ) - ∏ i ∈ Finset.range n, rate i / (1 + rate i)) := by
    funext n
    rw [exponentialClockPartialComplement_lintegral μ E rate hLaw hrate hIndep n]
    have hp : 0 ≤ ∏ i ∈ Finset.range n, rate i / (1 + rate i) := by
      apply Finset.prod_nonneg
      intro i hi
      exact div_nonneg (le_of_lt (hrate i)) (by linarith [hrate i])
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp]
  rw [hEq]
  exact hofReal

/-- Under the pathwise nonnegativity of the clocks, the complements of the
finite Laplace products increase and stay between zero and one. -/
theorem exponentialClockPartialComplement_mono_bounded
    {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω)
    (hE : ∀ n, 0 ≤ E n ω) :
    Monotone (fun n => exponentialClockPartialComplement E n ω) ∧
      ∀ n, 0 ≤ exponentialClockPartialComplement E n ω ∧
        exponentialClockPartialComplement E n ω ≤ 1 := by
  constructor
  · intro m n hmn
    unfold exponentialClockPartialComplement
    apply tsub_le_tsub_left
    apply (antitone_nat_of_succ_le fun k => ?_) hmn
    rw [Finset.prod_range_succ]
    apply mul_le_of_le_one_right (by positivity)
    have hle : Real.exp (-E k ω) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [hE k]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)
  · intro n
    unfold exponentialClockPartialComplement
    constructor
    · positivity
    · exact tsub_le_self

/-- The second implication of `exp-loi-0-1`: independent exponential clocks
with positive rates and divergent reciprocal-rate sum have infinite total
time almost surely. The proof follows the course's finite product, monotone
convergence, and finite-total strict-bound steps. -/
theorem exponential_sum_infinite_ae_of_nonsummable_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hrate : ∀ n, 0 < rate n)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hIndep : iIndepFun E μ)
    (hdiv : ¬ Summable (fun n => 1 / rate n)) :
    ∀ᵐ ω ∂μ, exponentialClockTotal E ω = ∞ := by
  let A : ℕ → Ω → ℝ≥0∞ := fun n => exponentialClockPartialComplement E n
  have hE_nonneg := exponential_clocks_nonnegative_ae μ E rate hLaw
  have hmono : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) := by
    filter_upwards [hE_nonneg] with ω hω
    exact (exponentialClockPartialComplement_mono_bounded E ω hω).1
  have hbound : ∀ᵐ ω ∂μ, ∀ n, A n ω ≤ 1 := by
    filter_upwards [hE_nonneg] with ω hω n
    exact (exponentialClockPartialComplement_mono_bounded E ω hω).2 n |>.2
  have hint := exponentialClockPartialComplement_integral_tendsto_one μ E rate
    hLaw hrate hIndep hdiv
  have hconv := monotone_bounded_integrals_tendsto_one_ae μ A hmono hbound hint
  filter_upwards [hconv, hE_nonneg] with ω hωconv hωnonneg
  by_contra hT
  obtain ⟨c, hc, hAc⟩ := exponentialClock_partial_complement_strict_bound
    E ω hωnonneg (by simpa [exponentialClockTotal] using hT)
  have hle : (1 : ℝ≥0∞) ≤ c := le_of_tendsto' hωconv hAc
  exact (not_le_of_gt hc) hle

end

end ProSto.Poisson
