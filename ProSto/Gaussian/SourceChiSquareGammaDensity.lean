import ProSto.Gaussian.CochranGammaInductionSource
import ProSto.Gaussian.SourceChiSquareLawAndMean
import Mathlib.Probability.Density

/-! The chi-square/Gamma identification and the shape-rate density in
`ch-gaussiennes.tex`, lines 310–315. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Gaussian

/-- The displayed density in shape-rate parameters, with its indicator on
the nonnegative half-line. -/
noncomputable def gammaShapeRateDensity (a r : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Set.Ici 0).indicator
    (fun y : ℝ => r ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(r * y))) x)

private theorem gammaShapeRateDensity_eq (a r : ℝ) :
    gammaShapeRateDensity a r = gammaPDF a r := by
  funext x
  simp only [gammaShapeRateDensity, Set.indicator_apply, Set.mem_Ici, gammaPDF_eq]

/-- The printed shape-rate formula defines the law as a Lebesgue density
and gives its probability density on the original space. -/
theorem gamma_random_variable_shape_rate_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hY : HasLaw Y (gammaMeasure a r) P) :
    P.map Y = volume.withDensity (gammaShapeRateDensity a r) ∧
      pdf Y P volume =ᵐ[volume] gammaShapeRateDensity a r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hm : Measurable (gammaPDF a r) := ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)
  have hpdf : HasPDF Y P volume := (hasPDF_iff_of_aemeasurable hY.aemeasurable).mpr (by
    rw [hY.map_eq]
    exact ⟨inferInstance, withDensity_absolutelyContinuous _ _⟩)
  rw [gammaShapeRateDensity_eq]
  exact ⟨hY.map_eq, (pdf.eq_of_map_eq_withDensity' _ hm.aemeasurable).mp hY.map_eq⟩

/-- The chi-square measure itself has Gamma shape n/2 and rate 1/2 and the
displayed Lebesgue density in positive dimension. -/
theorem chi_square_positive_gamma_shape_rate_density (n : ℕ) (hn : 0 < n) :
    chiSquareLaw n = gammaMeasure ((n : ℝ) / 2) (1 / 2) ∧
      chiSquareLaw n = volume.withDensity (gammaShapeRateDensity ((n : ℝ) / 2) (1 / 2)) := by
  rw [chiSquareLaw_eq_gammaMeasure n hn, gammaShapeRateDensity_eq]
  exact ⟨rfl, rfl⟩

/-- The sum of squares of any n independent standard Gaussian observations
has Gamma shape n/2 and rate 1/2 for n>0, with the displayed density. -/
theorem iid_gaussian_sum_sq_gamma_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → ℝ} (hI : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    let S := fun ω => ∑ i, Z i ω ^ 2
    HasLaw S (gammaMeasure ((n : ℝ) / 2) (1 / 2)) P ∧
      P.map S = volume.withDensity (gammaShapeRateDensity ((n : ℝ) / 2) (1 / 2)) ∧
      pdf S P volume =ᵐ[volume] gammaShapeRateDensity ((n : ℝ) / 2) (1 / 2) := by
  have hs := (iid_standard_gaussian_sum_sq_hasLaw hI hZ).2
  rw [chiSquareLaw_eq_gammaMeasure n hn] at hs
  exact ⟨hs, gamma_random_variable_shape_rate_density (by positivity) (by norm_num) hs⟩

/-- In dimension zero the empty sum has the point mass at zero. The
shape-zero specialization of the printed Gamma density induces zero mass. -/
theorem chi_square_zero_and_shape_zero_gamma :
    chiSquareLaw 0 = Measure.dirac 0 ∧ gammaMeasure 0 (1 / 2) = 0 ∧
      chiSquareLaw 0 ≠ gammaMeasure 0 (1 / 2) := by
  have hc : chiSquareLaw 0 = Measure.dirac 0 := by
    rw [chiSquareLaw_eq_iteratedStandardNormalSquareLaw]
    rfl
  have hg : gammaMeasure 0 (1 / 2) = 0 := by
    have hz : gammaPDF 0 (1 / 2) = 0 := by
      funext x
      simp [gammaPDF_eq, Real.Gamma_zero]
    rw [gammaMeasure, hz, withDensity_zero]
  exact ⟨hc, hg, by rw [hc, hg]; exact Measure.dirac_ne_zero⟩

end ProSto.Gaussian
