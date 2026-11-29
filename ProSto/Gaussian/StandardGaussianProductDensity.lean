import ProSto.Gaussian.StandardGaussianDensityProduct
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product measure density of independent standard Gaussian coordinates

Source: `ch-gaussiennes.tex`, proof of `gaudens`, lines 243–245. This module
formalizes the preceding product of one-dimensional Gaussian densities as a
Radon–Nikodym density of the product measure, using the finite product measure
and Fubini steps. It does not yet apply the affine change of variables.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

private theorem lintegral_fin_pi_prod
    {n : ℕ} (μ : Fin n → Measure ℝ) (f : Fin n → ℝ → ENNReal)
    [∀ i, SigmaFinite (μ i)]
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      let μ' : Fin (n + 1) → Measure ℝ := μ
      have hsplit := measurePreserving_piFinSuccAbove μ' 0
      rw [← hsplit.symm.lintegral_comp (by fun_prop)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
        Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      have hleft : AEMeasurable (f 0) (μ' 0) := (hf 0).aemeasurable
      have hright : AEMeasurable
          (fun x : Fin n → ℝ => ∏ i, f (Fin.succ i) (x i))
          (Measure.pi (fun j => μ' (Fin.succ j))) := by
        have hmeas : Measurable
            (fun x : Fin n → ℝ => ∏ i, f (Fin.succ i) (x i)) := by
          apply Finset.measurable_prod Finset.univ
          intro i hi
          exact (hf (Fin.succ i)).comp (measurable_pi_apply i)
        exact hmeas.aemeasurable
      rw [lintegral_prod_mul hleft hright]
      rw [ih (fun i => μ' (Fin.succ i)) (fun i => f (Fin.succ i))
        (fun i => hf (Fin.succ i))]

/-- The product of standard one-dimensional Gaussian laws has the product of
their PDFs as its density with respect to finite-dimensional Lebesgue measure.
The proof checks rectangles, as in the course's product-of-coordinate-
densities step. -/
theorem standard_gaussian_product_measure_has_density
    (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin n → ℝ =>
        ∏ i, gaussianPDF 0 1 (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  rw [volume_pi]
  rw [← lintegral_indicator
    (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  -- The indicator of a rectangle factors coordinatewise, and Tonelli then
  -- gives the product of the one-dimensional Gaussian probabilities.
  have hfactor (x : Fin n → ℝ) :
      Set.indicator (Set.pi Set.univ s)
          (fun x => ∏ i, gaussianPDF 0 1 (x i)) x =
        ∏ i, (s i).indicator (fun y => gaussianPDF 0 1 y) (x i) := by
    classical
    by_cases hx : x ∈ Set.pi Set.univ s
    · have hx' : ∀ i, x i ∈ s i := by simpa using hx
      simp [hx']
    · have hx' : ∃ i, x i ∉ s i := by
        rw [Set.mem_pi] at hx
        simpa using hx
      rcases hx' with ⟨i, hi⟩
      have hprod :
          ∏ i, (s i).indicator (fun y => gaussianPDF 0 1 y) (x i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [Set.indicator, hi]
      simpa [Set.indicator, hx] using hprod.symm
  rw [lintegral_congr_ae (ae_of_all _ hfactor)]
  rw [lintegral_fin_pi_prod (fun _ => volume)
    (fun i => (s i).indicator (fun y => gaussianPDF 0 1 y))]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [lintegral_indicator (hs i)]
    rw [gaussianReal_of_var_ne_zero 0 (v := 1) (by norm_num)]
    rw [withDensity_apply _ (hs i)]
  · intro i
    exact (measurable_gaussianPDF 0 1).indicator (hs i)

/-- The previous measure identity with the pointwise product rewritten as the
closed density displayed in the source. This uses the audited coordinatewise
normalizer and exponent regrouping. -/
theorem standard_gaussian_product_measure_has_explicit_density
    (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin n → ℝ =>
        ENNReal.ofReal
          ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
            Real.exp (-(∑ i, (x i) ^ 2) / 2))) := by
  rw [standard_gaussian_product_measure_has_density]
  congr 1
  funext x
  simp_rw [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    (f := fun i => gaussianPDFReal 0 1 (x i))]
  · rw [standard_gaussian_pdf_product]
  · intro i hi
    exact gaussianPDFReal_nonneg 0 1 (x i)

end ProSto.Gaussian
