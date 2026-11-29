import ProSto.Poisson.CtmcSourceWaitingArray
import ProSto.Poisson.CompetingExponentialClockIntegral
import Mathlib.Probability.Independence.Integration

/-! Source `nonexpl`: actual finite sums of independent exponential waits
have the displayed Laplace product. Clipping to ENNReal preserves every
original wait almost surely; no finite-transform contract is assumed. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourceCtmc_laplace_add (θ : ℝ) (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    nonExplosionLaplaceWeight θ (a+b) = nonExplosionLaplaceWeight θ a * nonExplosionLaplaceWeight θ b := by
  simp only [nonExplosionLaplaceWeight, ha, hb, ENNReal.add_eq_top, or_self, ite_false]
  rw [ENNReal.toReal_add ha hb, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem sourceCtmc_laplace_finite_sum {I : Type*} [Fintype I] (θ : ℝ) (x : I → ℝ) :
    nonExplosionLaplaceWeight θ (∑ i, ENNReal.ofReal (x i)) =
      ∏ i, nonExplosionLaplaceWeight θ (ENNReal.ofReal (x i)) := by
  classical
  have hs (s : Finset I) : nonExplosionLaplaceWeight θ (∑ i ∈ s, ENNReal.ofReal (x i)) =
      ∏ i ∈ s, nonExplosionLaplaceWeight θ (ENNReal.ofReal (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp [nonExplosionLaplaceWeight]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        sourceCtmc_laplace_add θ _ _ ENNReal.ofReal_ne_top (by simp [ENNReal.sum_eq_top]), ih]
  exact hs Finset.univ

theorem sourceCtmc_one_laplace (rate θ : ℝ) (hr : 0 < rate) (hθ : 0 < θ) :
    (∫⁻ x : ℝ, nonExplosionLaplaceWeight θ (ENNReal.ofReal x) ∂expMeasure rate) =
      ENNReal.ofReal ((1+θ/rate)⁻¹) := by
  haveI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hr
  have hpos : 0 ≤ᵐ[expMeasure rate] (fun x : ℝ => x) :=
    exponential_law_nonnegative_ae (expMeasure rate) id rate ⟨aemeasurable_id, Measure.map_id⟩
  have heq : (fun x : ℝ => nonExplosionLaplaceWeight θ (ENNReal.ofReal x)) =ᵐ[expMeasure rate]
      fun x => ENNReal.ofReal (Real.exp (-θ*x)) := by
    filter_upwards [hpos] with x hx
    simp [nonExplosionLaplaceWeight, ENNReal.toReal_ofReal hx]
  rw [lintegral_congr_ae heq]
  have hint : Integrable (fun x : ℝ => Real.exp (-θ*x)) (expMeasure rate) := by
    by_contra hn
    have hz := integral_undef hn
    rw [integral_exp_neg_mul_expMeasure hr hθ] at hz
    exact (div_pos hr (add_pos hr hθ)).ne' hz
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun x => Real.exp_nonneg (-θ*x))), integral_exp_neg_mul_expMeasure hr hθ]
  congr 1
  field_simp

theorem sourceCtmc_independent_finite_laplace
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : I → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (rate : I → ℝ) (hr : ∀ i, 0 < rate i)
    (hlaw : ∀ i, HasLaw (U i) (expMeasure (rate i)) P) (hi : iIndepFun U P)
    (θ : ℝ) (hθ : 0 < θ) :
    (∫⁻ ω, nonExplosionLaplaceWeight θ (∑ i, ENNReal.ofReal (U i ω)) ∂P) =
      ∏ i, ENNReal.ofReal ((1+θ/rate i)⁻¹) := by
  let F : ℝ → ℝ≥0∞ := fun x => nonExplosionLaplaceWeight θ (ENNReal.ofReal x)
  have hF : Measurable F := by
    simp only [F, nonExplosionLaplaceWeight, ENNReal.ofReal_ne_top, ite_false]
    fun_prop
  have hIF := hi.comp (fun _ => F) (fun _ => hF)
  simp_rw [sourceCtmc_laplace_finite_sum]
  change (∫⁻ ω, ∏ i, (F ∘ U i) ω ∂P) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hIF (fun i => hF.comp (hU i))]
  apply Finset.prod_congr rfl
  intro i hi
  change (∫⁻ ω, F (U i ω) ∂P) = _
  rw [(hlaw i).lintegral_comp hF.aemeasurable]
  exact sourceCtmc_one_laplace (rate i) θ (hr i) hθ

end ProSto.Poisson
