import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import ProSto.Poisson.ExponentialClockPartialLimits

/-!
# Exponential-clock divergence: Laplace, products, and monotone limits

Source: second implication of `exp-loi-0-1`, `ch-poisson.tex`, lines 306–312,
and its product/series footnote, lines 313–316. This module establishes the
one-variable Laplace transform and the finite independent-product identity,
then proves that the deterministic partial products of the transforms tend
to zero when the reciprocal-rate series diverges. It also isolates the
monotone-convergence step used in the course: bounded increasing functions
whose expectations tend to one converge pointwise almost surely to one.

This last lemma is the MCT/probability-one part of the argument. The
identification of the random partial-product limit with the exponential of
the extended total time remains a separate bridge.
Lean indexes `E` from zero, with index zero representing course term `E₁`.
-/

open MeasureTheory ProbabilityTheory
open Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Monotone convergence on a probability space: if `fₙ` increases between
zero and one and its integrals tend to one, then its pointwise limit is one
almost surely. This is the abstract MCT step used for
`fₙ = 1 - exp(-E₁)⋯exp(-Eₙ)` in `exp-loi-0-1`, lines 306–312. -/
theorem monotone_bounded_integrals_tendsto_one_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ≥0∞)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n => f n ω))
    (hbound : ∀ᵐ ω ∂μ, ∀ n, f n ω ≤ 1)
    (hint : Filter.Tendsto (fun n => ∫⁻ ω, f n ω ∂μ)
      Filter.atTop (nhds 1)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => f n ω) Filter.atTop (nhds 1) := by
  have hF : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) μ := aemeasurable_const
  have hintF : Filter.Tendsto (fun n => ∫⁻ ω, f n ω ∂μ)
      Filter.atTop (nhds (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ)) := by
    simpa [lintegral_const, measure_univ] using hint
  have hfinite : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) ≠ ∞ := by
    simp [lintegral_const, measure_univ]
  exact tendsto_of_lintegral_tendsto_of_monotone hF hintF hmono hbound hfinite

/-- If every finite value of an extended total time gives a uniform strict
upper bound below one for the increasing partial quantities, then the MCT
conclusion forces the total time to be infinite almost surely. The pointwise
strict bound is the partial-sum estimate for `1 - exp(-Sₙ)` in the course's
argument (lines 306–312). -/
theorem total_time_eq_top_ae_of_monotone_partial_quantities
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ≥0∞) (T : Ω → ℝ≥0∞)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n => f n ω))
    (hbound : ∀ᵐ ω ∂μ, ∀ n, f n ω ≤ 1)
    (hint : Filter.Tendsto (fun n => ∫⁻ ω, f n ω ∂μ)
      Filter.atTop (nhds 1))
    (hfinite : ∀ ω, T ω ≠ ∞ → ∃ c : ℝ≥0∞, c < 1 ∧ ∀ n, f n ω ≤ c) :
    ∀ᵐ ω ∂μ, T ω = ∞ := by
  have hconv := monotone_bounded_integrals_tendsto_one_ae μ f hmono hbound hint
  filter_upwards [hconv] with ω hω
  by_contra hT
  obtain ⟨c, hc, hfc⟩ := hfinite ω hT
  have hle : (1 : ℝ≥0∞) ≤ c := le_of_tendsto' hω (fun n => hfc n)
  exact (not_le_of_gt hc) hle

/-- The Laplace transform at one of Mathlib's exponential measure, computed
from its density: `E[e⁻ˣ] = r/(1+r)`. -/
theorem integral_exp_neg_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, Real.exp (-x) ∂expMeasure r = r / (1 + r) := by
  rw [expMeasure, gammaMeasure]
  have hpdf_meas : Measurable (gammaPDF 1 r) := by
    change Measurable (fun x => ENNReal.ofReal (gammaPDFReal 1 r x))
    exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 r)
  have hpdf_lt_top : ∀ᵐ x ∂volume, gammaPDF 1 r x < ∞ := by
    filter_upwards with x
    simp [gammaPDF]
  rw [integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt_top]
  have hpdf (x : ℝ) : (gammaPDF 1 r x).toReal =
      if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx]
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp [hx, Real.Gamma_one]
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [gammaPDF_of_neg hx']
      simp [hx]
  calc
    (∫ x, (gammaPDF 1 r x).toReal • Real.exp (-x) ∂volume) =
        ∫ x, Set.indicator (Ici 0)
          (fun x : ℝ => r * Real.exp (-(r + 1) * x)) x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hpdf x]
      by_cases hx : 0 ≤ x
      · have hxmem : x ∈ Ici (0 : ℝ) := mem_Ici.mpr hx
        rw [ite_eq_left hx, Set.indicator_of_mem hxmem]
        simp only [smul_eq_mul]
        calc
          r * Real.exp (-(r * x)) * Real.exp (-x) =
              r * (Real.exp (-(r * x)) * Real.exp (-x)) := by ring
          _ = r * Real.exp (-(r * x) + -x) := by rw [Real.exp_add]
          _ = r * Real.exp (-(r + 1) * x) := by
            congr 2
            ring
      · simp [hx]
    _ = ∫ x in Ici 0, r * Real.exp (-(r + 1) * x) ∂volume :=
      integral_indicator measurableSet_Ici
    _ = ∫ x in Ioi 0, r * Real.exp (-(r + 1) * x) ∂volume := by
      rw [integral_Ici_eq_integral_Ioi]
    _ = r * ∫ x in Ioi 0, Real.exp (-(r + 1) * x) ∂volume :=
      integral_const_mul _ _
    _ = r * ((1 / (r + 1) : ℝ) ^ (1 : ℝ) * Real.Gamma 1) := by
      congr 1
      have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := 1) (r := r + 1) (by norm_num) (by linarith)
      have hgamma' : ∫ x in Ioi 0, Real.exp (-((r + 1) * x)) ∂volume =
          (1 / (r + 1) : ℝ) ^ (1 : ℝ) * Real.Gamma 1 := by
        convert hgamma using 1
        · norm_num [Real.rpow_zero]
      have hgamma'' : ∫ x in Ioi 0, Real.exp (-(r + 1) * x) ∂volume =
          (1 / (r + 1) : ℝ) ^ (1 : ℝ) * Real.Gamma 1 := by
        calc
          ∫ x in Ioi 0, Real.exp (-(r + 1) * x) ∂volume =
              ∫ x in Ioi 0, Real.exp (-((r + 1) * x)) ∂volume := by
                apply integral_congr_ae
                filter_upwards with x
                congr 1
                ring
          _ = (1 / (r + 1) : ℝ) ^ (1 : ℝ) * Real.Gamma 1 := hgamma'
      simpa only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul] using hgamma''
    _ = r / (1 + r) := by
      simp only [Real.Gamma_one, Real.rpow_one]
      field_simp
      ring

/-- A variable with exponential law has the corresponding Laplace
expectation. -/
theorem hasLaw_exp_laplace_at_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (E : Ω → ℝ) (r : ℝ) (hE : HasLaw E (expMeasure r) μ) (hr : 0 < r) :
    ∫ ω, Real.exp (-E ω) ∂μ = r / (1 + r) := by
  calc
    ∫ ω, Real.exp (-E ω) ∂μ =
        ∫ x, Real.exp (-x) ∂expMeasure r :=
          hE.integral_comp (f := fun x : ℝ => Real.exp (-x)) (by fun_prop)
    _ = r / (1 + r) := integral_exp_neg_expMeasure hr

/-- For an independent finite family, the expectation of the product of the
exponential transforms is the product of their individual Laplace
expectations. -/
theorem independent_exp_transform_partial_product
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (hE : ∀ n, AEMeasurable (E n) μ)
    (hIndep : iIndepFun E μ) (n : ℕ) :
    ∫ ω, ∏ i ∈ Finset.range n, Real.exp (-E i ω) ∂μ =
      ∏ i ∈ Finset.range n, ∫ ω, Real.exp (-E i ω) ∂μ := by
  classical
  let F : ℕ → Ω → ℝ := fun i ω => Real.exp (-E i ω)
  have hFmeas (i : ℕ) : AEMeasurable (F i) μ :=
    Real.measurable_exp.comp_aemeasurable (measurable_neg.comp_aemeasurable (hE i))
  have hFindep : iIndepFun F μ :=
    hIndep.comp (g := fun (_i : ℕ) (x : ℝ) => Real.exp (-x))
      (fun (_i : ℕ) => by fun_prop)
  have hfactor (k : ℕ) :
      ∫ ω, ∏ i ∈ Finset.range k, F i ω ∂μ =
        ∏ i ∈ Finset.range k, ∫ ω, F i ω ∂μ := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
        have hIndepProd := hFindep.indepFun_prod_range_succ₀ hFmeas k
        have hProdMeas : AEMeasurable
            (∏ i ∈ Finset.range k, F i) μ := by fun_prop
        calc
          ∫ ω, ∏ i ∈ Finset.range (k + 1), F i ω ∂μ =
              ∫ ω, (∏ i ∈ Finset.range k, F i ω) * F k ω ∂μ := by
                apply integral_congr_ae
                filter_upwards with ω
                simp [Finset.prod_range_succ]
          _ = (∫ ω, (∏ i ∈ Finset.range k, F i) ω ∂μ) *
                (∫ ω, F k ω ∂μ) :=
              by
                simpa only [Finset.prod_apply] using
                  hIndepProd.integral_fun_mul_eq_mul_integral
                    hProdMeas.aestronglyMeasurable (hFmeas k).aestronglyMeasurable
          _ = (∏ i ∈ Finset.range k, ∫ ω, F i ω ∂μ) *
                ∫ ω, F k ω ∂μ := by
                  simpa only [Finset.prod_apply] using
                    congrArg (fun z => z * (∫ ω, F k ω ∂μ)) ih
          _ = ∏ i ∈ Finset.range (k + 1), ∫ ω, F i ω ∂μ := by
                rw [Finset.prod_range_succ]
  simpa [F] using hfactor n

/-- Under the source's independence hypothesis, the finite Laplace product
equals the product of `rₙ/(1+rₙ)` for all terms before `n`. -/
theorem independent_exp_transform_rates_partial_product
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hrate : ∀ n, 0 < rate n)
    (hIndep : iIndepFun E μ) (n : ℕ) :
    ∫ ω, ∏ i ∈ Finset.range n, Real.exp (-E i ω) ∂μ =
      ∏ i ∈ Finset.range n, rate i / (1 + rate i) := by
  rw [independent_exp_transform_partial_product μ E
    (fun i => (hLaw i).aemeasurable) hIndep n]
  apply Finset.prod_congr rfl
  intro i hi
  exact hasLaw_exp_laplace_at_one (E i) (rate i) (hLaw i) (hrate i)

/-- The deterministic finite products of the Laplace factors tend to zero
when the reciprocal-rate series diverges. This is the footnote comparison
applied to `aₙ=1/rₙ`, followed by taking reciprocals. -/
theorem reciprocal_laplace_partial_product_tendsto_zero
    (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n)
    (hdiv : ¬ Summable (fun n => 1 / rate n)) :
    Filter.Tendsto
      (fun n => ∏ i ∈ Finset.range n, rate i / (1 + rate i))
      Filter.atTop (nhds 0) := by
  let a : ℕ → ℝ := fun n => 1 / rate n
  have ha : ∀ n, 0 ≤ a n := fun n => le_of_lt (one_div_pos.mpr (hrate n))
  have hprodAtTop : Filter.Tendsto (clockPartialProduct a) Filter.atTop Filter.atTop := by
    apply (clockPartialProduct_tendsto_atTop_iff_sum a ha).2
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).mp hdiv
  have hrecip : (fun n => ∏ i ∈ Finset.range n, rate i / (1 + rate i)) =
      fun n => (clockPartialProduct a n)⁻¹ := by
    funext n
    simp only [clockPartialProduct, a, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hr := hrate i
    have hfactor : rate i / (1 + rate i) = (1 + 1 / rate i)⁻¹ := by
      field_simp
      ring
    exact hfactor
  rw [hrecip]
  exact tendsto_inv_atTop_zero.comp hprodAtTop

end ProSto.Poisson
