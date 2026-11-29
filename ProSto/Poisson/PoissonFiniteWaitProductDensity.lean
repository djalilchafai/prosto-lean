import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Pi

/-! Source `stato` (i): the actual joint waiting density is the product of
its exponential coordinate densities. Tonelli is proved on rectangles. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

private theorem poisson_lintegral_fin_pi_prod
    {n : ℕ} (μ : Fin n → Measure ℝ) (f : Fin n → ℝ → ℝ≥0∞)
    [∀ i, SigmaFinite (μ i)] (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let μ' : Fin (n+1) → Measure ℝ := μ
    have he := measurePreserving_piFinSuccAbove μ' 0
    rw [← he.symm.lintegral_comp (by fun_prop)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
      Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have h₁ : AEMeasurable (f 0) (μ' 0) := (hf 0).aemeasurable
    have h₂ : AEMeasurable (fun x : Fin n → ℝ => ∏ i, f (Fin.succ i) (x i))
        (Measure.pi (fun i => μ' (Fin.succ i))) := by
      exact (Finset.measurable_prod _ (fun i _ => (hf (Fin.succ i)).comp (measurable_pi_apply i))).aemeasurable
    rw [lintegral_prod_mul h₁ h₂, ih (fun i => μ' (Fin.succ i))
      (fun i => f (Fin.succ i)) (fun i => hf (Fin.succ i))]

/-- The product exponential waiting measure has its actual product density. -/
theorem poisson_finite_wait_product_density (rate : ℝ) (hr : 0 < rate) (n : ℕ) :
    Measure.pi (fun _ : Fin n => expMeasure rate) =
      volume.withDensity (fun x : Fin n → ℝ => ∏ i, exponentialPDF rate (x i)) := by
  let := isProbabilityMeasure_expMeasure hr
  apply Measure.pi_eq
  intro s hs
  have hS : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  rw [withDensity_apply _ hS, volume_pi, ← lintegral_indicator hS]
  have he (x : Fin n → ℝ) :
      (Set.pi Set.univ s).indicator (fun x => ∏ i, exponentialPDF rate (x i)) x =
        ∏ i, (s i).indicator (exponentialPDF rate) (x i) := by
    classical
    by_cases hx : x ∈ Set.pi Set.univ s
    · have hi : ∀ i, x i ∈ s i := by simpa using hx
      simp [hi]
    · have hi : ∃ i, x i ∉ s i := by simpa using hx
      obtain ⟨i, hi⟩ := hi
      have hz : (∏ j, (s j).indicator (exponentialPDF rate) (x j)) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simpa [hx] using hz.symm
  rw [lintegral_congr_ae (ae_of_all _ he),
    poisson_lintegral_fin_pi_prod (fun _ => volume) (fun i => (s i).indicator (exponentialPDF rate))
      (fun i => (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal rate)).indicator (hs i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [lintegral_indicator (hs i), expMeasure, gammaMeasure, withDensity_apply _ (hs i)]
  rfl

end ProSto.Poisson
