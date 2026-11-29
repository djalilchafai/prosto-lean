import ProSto.Gaussian.WickProductIntegrability

/-!
# Centered Gaussian symmetry and odd linear-form products

Source: `ch-gaussiennes.tex:wick`, the odd-moment assertion following the
formula. Symmetry is derived from the actual Gaussian characteristic function.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- A centered Gaussian measure is invariant under simultaneous negation. -/
theorem wick_centeredGaussian_map_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] (hcenter : (∫ x, x ∂μ) = 0) :
    μ.map (fun x => -x) = μ := by
  apply Measure.ext_of_charFunDual
  funext L
  change charFunDual (μ.map (-ContinuousLinearMap.id ℝ E)) L = _
  rw [charFunDual_map, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have hcomp : L.comp (-ContinuousLinearMap.id ℝ E) = -L := by ext x; simp
  rw [hcomp]
  rw [integral_complex_ofReal, integral_complex_ofReal]
  have hz : (∫ x, L x ∂μ) = 0 := by rw [IsGaussian.integral_dual L, hcenter, map_zero]
  simp [hz, variance_neg, integral_neg]

/-- Every odd product of linear forms of a centered Gaussian vector vanishes. -/
theorem wick_odd_linearForm_product
    {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X)
    (hg : HasGaussianLaw X P) (hc : (∫ ω, X ω ∂P) = 0)
    (s : Finset ι) (hodd : Odd s.card) (L : ι → E →L[ℝ] ℝ) :
    (∫ ω, ∏ i ∈ s, L i (X ω) ∂P) = 0 := by
  let μ := P.map X
  haveI : IsGaussian μ := hg.isGaussian_map
  have hcenter : (∫ x, x ∂μ) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    exact hc
  have hsym := wick_centeredGaussian_map_neg μ hcenter
  let f : E → ℝ := fun x => ∏ i ∈ s, L i x
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hneg (x : E) : f (-x) = - f x := by
    simp only [f, map_neg, Finset.prod_neg]
    rw [hodd.neg_pow]
    simp
  have he : (∫ x, f x ∂μ) = -(∫ x, f x ∂μ) := by
    calc
      _ = ∫ x, f x ∂μ.map (fun x => -x) := by rw [hsym]
      _ = ∫ x, f (-x) ∂μ := integral_map (by fun_prop) hf.aestronglyMeasurable
      _ = -(∫ x, f x ∂μ) := by simp_rw [hneg]; rw [integral_neg]
  have hz : (∫ x, f x ∂μ) = 0 := by linarith
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable] at hz
  exact hz

end ProSto.Gaussian
