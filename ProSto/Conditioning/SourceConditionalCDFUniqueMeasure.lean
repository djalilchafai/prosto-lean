import ProSto.Conditioning.SourceConditionalRealCDFExtension
import Mathlib.Probability.CDF

/-! The unique section measure for the repaired real conditional CDF in
ch-conditionnement.tex, lines 1079–1085. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- The ordinary CDF of the constructed Stieltjes probability agrees with
the source's real function at every threshold, for every conditioning value. -/
theorem source_conditional_stieltjes_cdf
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) :
    cdf (conditionalStieltjesMeasure ρ z₀ y) = modifiedConditionalDistributionFunction ρ z₀ y := by
  obtain ⟨_,_,_,_,h0,h1,_,_⟩ := source_real_conditional_cdf_extension ρ z₀ y
  exact cdf_measure_stieltjesFunction _ h0 h1

/-- The real-valued half-line masses characterize a unique Borel probability
on ℝ for every y, including the exceptional conditioning values. -/
theorem source_real_conditional_cdf_existsUnique_measure
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) :
    ∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧
      ∀ t : ℝ, Q.real (Iic t) = modifiedConditionalDistributionFunction ρ z₀ y t := by
  let Q := conditionalStieltjesMeasure ρ z₀ y
  let : IsProbabilityMeasure Q := conditionalStieltjesMeasure_isProbabilityMeasure ρ z₀ y
  have hQ (t : ℝ) : Q.real (Iic t) = modifiedConditionalDistributionFunction ρ z₀ y t := by
    rw [← cdf_eq_real, ← source_conditional_stieltjes_cdf]
  refine ⟨Q, ⟨inferInstance, hQ⟩, ?_⟩
  rintro R ⟨hR,h⟩
  let : IsProbabilityMeasure R := hR
  refine Measure.ext_of_Iic R Q fun t => ?_
  rw [← ofReal_measureReal (μ := R), ← ofReal_measureReal (μ := Q), h, hQ]

/-- On the original probability space the prescribed CDF is explicitly the
infimum of the repaired rational versions for the law of the pair (Y,Z). -/
theorem source_original_real_conditional_cdf_existsUnique_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → F) (Z : Ω → ℝ) (hY : Measurable Y) (hZ : Measurable Z)
    (z₀ : ℝ) (y : F) :
    let ρ := P.map (fun ω => (Y ω,Z ω))
    ∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧
      ∀ t : ℝ, Q.real (Iic t) =
        ⨅ q : {q : ℚ // t < (q:ℝ)}, modifiedRationalHalfLineCDF ρ z₀ y q.1 := by
  intro ρ
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hZ).aemeasurable).mpr inferInstance
  simpa only [← modifiedConditionalDistributionFunction_eq_iInf ρ z₀ y] using
    source_real_conditional_cdf_existsUnique_measure ρ z₀ y

/-- At an exceptional y the everywhere-defined section is exactly the Dirac
measure at the chosen fallback point. In particular its jump belongs to Iic z₀. -/
theorem source_conditional_stieltjes_exceptional_dirac
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F)
    (hy : y ∉ rationalHalfLineDensityGoodSet ρ) :
    conditionalStieltjesMeasure ρ z₀ y = Measure.dirac z₀ := by
  obtain ⟨_,_,_,_,_,_,_,hu⟩ := source_real_conditional_cdf_extension ρ z₀ y
  have he := hu (cdf (Measure.dirac z₀)) (fun q => by
    rw [cdf_eq_real]
    by_cases h : z₀ ≤ (q:ℝ) <;>
      simp [modifiedRationalHalfLineCDF, hy, sourcePointMassRationalCDF,
        measureReal_def, Measure.dirac_apply', measurableSet_Iic, h])
  rw [← measure_cdf (Measure.dirac z₀), he]
  rfl

end ProSto.Conditioning
