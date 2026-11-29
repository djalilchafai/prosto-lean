import ProSto.Conditioning.ConditionalLawSourceTheorem

/-! Reverse original-space characterization required by the literal source
conditional-law uniqueness clause (ch-conditionnement.tex924–934). Actual
conditional indicator tests yield the joint factorization; that target is
NOT a premise. No standard-Borel assumption is needed for this reverse step. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem conditionalKernel_joint_of_indicator_condLExp
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hTest : ∀ A : Set E, MeasurableSet A →
      P⁻[(fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω => K (Y ω) A) :
    P.map (fun ω => (Y ω,X ω))=(P.map Y) ⊗ₘ K := by
  apply Measure.ext_prod
  intro S T hS hT
  have hYS : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' S) := ⟨S,hS,rfl⟩
  calc
    _ = P ((X ⁻¹' T) ∩ (Y ⁻¹' S)) := by
      rw [Measure.map_apply (hY.prodMk hX) (hS.prod hT)]
      congr 1
      ext ω
      simp [and_comm]
    _ = (P.restrict (Y ⁻¹' S)) (X ⁻¹' T) := (Measure.restrict_apply (hT.preimage hX)).symm
    _ = ∫⁻ ω in Y ⁻¹' S, T.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) ∂P := by
      rw [lintegral_indicator_const_comp hX hT,one_mul]
    _ = ∫⁻ ω in Y ⁻¹' S,
        P⁻[(fun ω => T.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) |
          MeasurableSpace.comap Y inferInstance] ω ∂P :=
      (setLIntegral_condLExp hY.comap_le P _ hYS).symm
    _ = ∫⁻ ω in Y ⁻¹' S, K (Y ω) T ∂P :=
      lintegral_congr_ae (ae_restrict_of_ae (hTest T hT))
    _ = ∫⁻ y in S, K y T ∂P.map Y :=
      (setLIntegral_map hS (Kernel.measurable_coe K hT) hY).symm
    _ = _ := (Measure.compProd_apply_prod hS hT).symm

 theorem conditionalKernel_joint_of_positive_tests
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hTest : ∀ φ : E → ℝ≥0∞, Measurable φ →
      P⁻[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun ω => ∫⁻ x, φ x ∂K (Y ω)) :
    P.map (fun ω => (Y ω,X ω))=(P.map Y) ⊗ₘ K := by
  apply conditionalKernel_joint_of_indicator_condLExp P X Y hX hY K
  intro A hA
  simpa only [lintegral_indicator_const hA,one_mul] using
    hTest (A.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hA)

 theorem conditionalKernel_joint_iff_positive_tests
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K] :
    P.map (fun ω => (Y ω,X ω))=(P.map Y) ⊗ₘ K ↔
      ∀ φ : E → ℝ≥0∞, Measurable φ →
        P⁻[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          fun ω => ∫⁻ x, φ x ∂K (Y ω) := by
  constructor
  · intro hj φ hφ
    exact conditionalKernel_original_condLExp P X Y hX hY K hj φ hφ
  · exact conditionalKernel_joint_of_positive_tests P X Y hX hY K

end ProSto.Conditioning
