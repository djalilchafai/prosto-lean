import ProSto.Gaussian.CochranSquareNormalPushforward

/-!
# The negative branch of the square change of variables

Source: `ch-gaussiennes.tex:308–312`. Reflection `x ↦ -x` maps the negative
half-line to the positive one; the standard-normal density and the square map
are both invariant under this reflection. This module derives the matching
negative-branch integral identity from the already proved positive branch.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Gaussian

/-- The Gaussian density is invariant under reflection. -/
private theorem gaussianPDF_reflection (x : ℝ) :
    gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
  simp [gaussianPDF, gaussianPDFReal_def]

/-- Reflection sends the negative square-preimage fiber onto its positive
counterpart. -/
private theorem neg_image_squarePreimage (B : Set ℝ) :
    (fun x : ℝ => -x) '' ((fun x : ℝ => x ^ 2) ⁻¹' B ∩ Iio 0) =
      (fun x : ℝ => x ^ 2) ⁻¹' B ∩ Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, ⟨hB, hx⟩, rfl⟩
    change x < 0 at hx
    refine ⟨?_, ?_⟩
    simpa [neg_sq] using hB
    change 0 < -x
    linarith
  · rintro ⟨hB, hy⟩
    change 0 < y at hy
    refine ⟨-y, ⟨?_, ?_⟩, by simp⟩
    simpa [neg_sq] using hB
    change -y < 0
    linarith

/-- The standard-normal density has equal mass on the negative square-preimage
fiber and on its positive reflection. -/
theorem lintegral_gaussianPDF_square_preimage_Iio_eq_Ioi
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫⁻ x in (fun x : ℝ => x ^ 2) ⁻¹' B ∩ Iio 0, gaussianPDF 0 1 x =
      ∫⁻ x in (fun x : ℝ => x ^ 2) ⁻¹' B ∩ Ioi 0, gaussianPDF 0 1 x := by
  let s : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' B ∩ Iio 0
  have hs : MeasurableSet s := (hB.preimage (by fun_prop)).inter measurableSet_Iio
  have hf' : ∀ x ∈ s, HasDerivWithinAt (fun x : ℝ => -x) (-1) s x := by
    intro x hx
    exact (hasDerivAt_neg x).hasDerivWithinAt
  have hInj : InjOn (fun x : ℝ => -x) s := by
    intro x hx y hy hxy
    linarith
  have hChange := lintegral_image_eq_lintegral_abs_deriv_mul hs hf' hInj
    (gaussianPDF 0 1)
  have hReflect :
      ∫⁻ x in s, ENNReal.ofReal |(-1 : ℝ)| * gaussianPDF 0 1 (-x) =
        ∫⁻ x in s, gaussianPDF 0 1 x := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_of_all _ fun x => gaussianPDF_reflection x] with x hx
    simp [hx]
  calc
    ∫⁻ x in (fun x : ℝ => x ^ 2) ⁻¹' B ∩ Iio 0, gaussianPDF 0 1 x =
        ∫⁻ x in s, gaussianPDF 0 1 x := by rfl
    _ = ∫⁻ x in s, ENNReal.ofReal |(-1 : ℝ)| * gaussianPDF 0 1 (-x) := by
          symm
          exact hReflect
    _ = ∫⁻ x in (fun x : ℝ => -x) '' s, gaussianPDF 0 1 x := hChange.symm
    _ = ∫⁻ x in (fun x : ℝ => x ^ 2) ⁻¹' B ∩ Ioi 0,
        gaussianPDF 0 1 x := by rw [neg_image_squarePreimage]

/-- By reflection, the negative half-line contributes the same half of the
Gamma density as the positive half-line. -/
theorem lintegral_gaussianPDF_square_preimage_Iio_eq_halfGamma
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫⁻ x in (fun x : ℝ => x ^ 2) ⁻¹' B ∩ Iio 0, gaussianPDF 0 1 x =
      ∫⁻ y in B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) := by
  rw [lintegral_gaussianPDF_square_preimage_Iio_eq_Ioi B hB]
  exact lintegral_gaussianPDF_square_preimage_Ioi_eq_halfGamma B hB

end ProSto.Gaussian
