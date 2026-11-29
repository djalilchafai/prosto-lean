import ProSto.Conditioning.SourceConditionalRationalRectangleOriginalLaw
import ProSto.Conditioning.SourceConditionalRealKernelPiLambda

/-! Extension from rational half-lines to the full real-coded joint law on the
original probability space, `ch-conditionnement.tex`, lines 1101–1112. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

noncomputable section
namespace ProSto.Conditioning

/-- For measurable B, extend the rational tests to all Borel sets using the
two finite measures in the second variable. Applying the same uniqueness
principle on measurable rectangles identifies the full original joint law. -/
theorem source_original_product_disintegration_two_pi_lambda
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (z₀ : ℝ) :
    let ρ := P.map (fun ω => (Y ω, Z ω))
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
      (hY.prodMk hZ).aemeasurable).mpr inferInstance
    let ν := P.map Y
    let Q := conditionalProbabilityKernel ρ z₀
    (∀ B : Set F, MeasurableSet B →
      IsFiniteMeasure (jointSectionMeasure ρ B) ∧
      IsFiniteMeasure ((ν.restrict B).bind Q) ∧
      jointSectionMeasure ρ B = (ν.restrict B).bind Q) ∧
    (∀ (B : Set F) (C : Set ℝ), MeasurableSet B → MeasurableSet C →
      P {ω | Y ω ∈ B ∧ Z ω ∈ C} = ∫⁻ y in B, Q y C ∂ν) ∧
    ρ = ν ⊗ₘ Q := by
  intro ρ ν Q
  have hp := hY.prodMk hZ
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel Q :=
    (source_original_conditional_kernel_pi_lambda P Y Z hY hZ z₀).2.2.2.2.2.1
  have hm : jointFirstMarginal ρ = ν := by
    change (P.map (fun ω => (Y ω, Z ω))).map Prod.fst = P.map Y
    rw [Measure.map_map measurable_fst hp]
    rfl
  have sections (B : Set F) (hB : MeasurableSet B) :
      IsFiniteMeasure (jointSectionMeasure ρ B) ∧
      IsFiniteMeasure ((ν.restrict B).bind Q) ∧
      jointSectionMeasure ρ B = (ν.restrict B).bind Q := by
    let L := jointSectionMeasure ρ B
    let R := (ν.restrict B).bind Q
    have hL : L univ = ν B := by
      rw [← hm, jointFirstMarginal_apply ρ hB]
      exact jointSectionMeasure_apply ρ hB MeasurableSet.univ
    have hR : R univ = ν B := by
      rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
      simp
    let _ : IsFiniteMeasure L := ⟨hL ▸ measure_lt_top ν B⟩
    let _ : IsFiniteMeasure R := ⟨hR ▸ measure_lt_top ν B⟩
    refine ⟨inferInstanceAs (IsFiniteMeasure L), inferInstanceAs (IsFiniteMeasure R), ?_⟩
    apply ext_of_generate_finite rationalIicPiSystem rationalIicPiSystem_generatesBorel
      rationalIicPiSystem_isPiSystem (μ := L) (ν := R) _ (hL.trans hR.symm)
    intro C hC
    obtain ⟨r,hr⟩ := mem_iUnion.mp hC
    obtain rfl : C = Iic (r : ℝ) := hr
    let C := Iic (r : ℝ)
    have hrat := source_original_rational_rectangle_chain P Y Z hY hZ z₀ B hB r
    have hreal : (L C).toReal = (R C).toReal := by
      rw [jointSectionMeasure_apply ρ hB measurableSet_Iic,
        Measure.bind_apply measurableSet_Iic Q.aemeasurable]
      exact (hrat.2.1.trans hrat.2.2).trans (integral_toReal
        (Q.measurable_coe measurableSet_Iic).aemeasurable
        (Eventually.of_forall (fun y => measure_lt_top (Q y) C)))
    have he := congrArg ENNReal.ofReal hreal
    simpa only [ENNReal.ofReal_toReal (measure_ne_top L C),
      ENNReal.ofReal_toReal (measure_ne_top R C)] using he
  have rectangle (B : Set F) (C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
      ρ (B ×ˢ C) = ∫⁻ y in B, Q y C ∂ν := by
    rw [← jointSectionMeasure_apply ρ hB hC, (sections B hB).2.2]
    exact Measure.bind_apply hC Q.aemeasurable
  refine ⟨sections, fun B C hB hC => (Measure.map_apply hp (hB.prod hC)).symm.trans
    (rectangle B C hB hC), ?_⟩
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨B, hB, C, hC, rfl⟩
    exact (rectangle B C hB hC).trans
      (Measure.compProd_apply_prod (μ := ν) (κ := Q) (s := B) (t := C) hB hC).symm
  · simp

end ProSto.Conditioning
