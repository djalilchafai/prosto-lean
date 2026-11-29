import ProSto.Conditioning.ConditionalLawSourceTheorem

/-! Identification by positive extended-valued tests on the original space,
`ch-conditionnement.tex`, lines 1145–1160. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section
namespace ProSto.Conditioning

/-- For a fixed conditioning event, extend its rectangle identity to every
nonnegative test by simple functions and increasing limits. -/
theorem source_original_positive_test_of_rectangles
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (Y : Ω → F) (hX : Measurable X)
    (K : Kernel F E) [IsMarkovKernel K] (B : Set F)
    (hrect : ∀ A : Set E, MeasurableSet A →
      (P.restrict (Y ⁻¹' B)) (X ⁻¹' A) = ∫⁻ y in B, K y A ∂P.map Y)
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ ω in Y ⁻¹' B, φ (X ω) ∂P) = ∫⁻ y in B, ∫⁻ x, φ x ∂K y ∂P.map Y := by
  apply Measurable.ennreal_induction (motive := fun f =>
    (∫⁻ ω in Y ⁻¹' B, f (X ω) ∂P) = ∫⁻ y in B, ∫⁻ x, f x ∂K y ∂P.map Y) _ _ _ hφ
  · intro c A hA
    simp only [lintegral_indicator_const_comp hX hA, lintegral_indicator_const hA,
      lintegral_const_mul c (K.measurable_coe hA), hrect A hA]
  · intro f g _ hf _ ihf ihg
    simp only [Pi.add_apply, lintegral_add_left (f := fun ω => f (X ω)) (hf.comp hX), lintegral_add_left hf,
      lintegral_add_left (measurable_conditionalKernel_lintegral K f hf), ihf, ihg]
  · intro f hf hmono ih
    have houter : Monotone (fun n y => ∫⁻ x, f n x ∂K y) :=
      fun i j hij y => lintegral_mono (hmono hij)
    simp only [lintegral_iSup (f := fun n ω => f n (X ω)) (fun n => (hf n).comp hX)
      (fun i j hij ω => hmono hij (X ω)),
      lintegral_iSup hf hmono,
      lintegral_iSup (fun n => measurable_conditionalKernel_lintegral K (f n) (hf n)) houter, ih]

/-- A single source-constructed kernel supplies both indicator-weighted
expectations and the middle marginal integral for all nonnegative measurable
tests. Its composition with Y is measurable for σ(Y), and hence is the
conditional Lebesgue expectation almost surely. -/
theorem source_original_positive_conditional_identification
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y) :
    ∃ K : Kernel F E, IsMarkovKernel K ∧ P.map (fun ω => (Y ω,X ω)) = (P.map Y) ⊗ₘ K ∧
      ∀ φ : E → ℝ≥0∞, Measurable φ →
        let g := fun y => ∫⁻ x, φ x ∂K y
        Measurable g ∧ Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => g (Y ω)) ∧
        (∀ B : Set F, MeasurableSet B →
          (∫⁻ ω, (Y ⁻¹' B).indicator (fun t => φ (X t)) ω ∂P) = ∫⁻ y in B, g y ∂P.map Y ∧
          (∫⁻ y in B, g y ∂P.map Y) = ∫⁻ ω, (Y ⁻¹' B).indicator (fun t => g (Y t)) ω ∂P) ∧
        P⁻[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          fun ω => g (Y ω) := by
  obtain ⟨K,hmark,hjoint,_⟩ := conditionalLaw_source_theorem P X Y hX hY
  let _ : IsMarkovKernel K := hmark
  refine ⟨K,hmark,hjoint,?_⟩
  intro φ hφ g
  have hY' : Measurable[MeasurableSpace.comap Y inferInstance] Y :=
    measurable_iff_comap_le.mpr le_rfl
  have hg : Measurable g := measurable_conditionalKernel_lintegral K φ hφ
  have hint (B : Set F) (hB : MeasurableSet B) :
      (∫⁻ ω in Y ⁻¹' B, φ (X ω) ∂P) = ∫⁻ y in B, g y ∂P.map Y := by
    apply source_original_positive_test_of_rectangles P X Y hX K B _ φ hφ
    intro A hA
    rw [Measure.restrict_apply (hX hA), ← Measure.compProd_apply_prod hB hA, ← hjoint,
      Measure.map_apply (hY.prodMk hX) (hB.prod hA)]
    congr 1
    ext ω
    exact and_comm
  refine ⟨hg,hg.comp hY',?_,?_⟩
  · intro B hB
    rw [lintegral_indicator (hY hB), lintegral_indicator (hY hB)]
    exact ⟨hint B hB, setLIntegral_map hB hg hY⟩
  · apply Filter.EventuallyEq.symm
    apply ae_eq_condLExp (hm := hY.comap_le) P _ (hg.comp hY')
    rintro _ ⟨B,hB,rfl⟩
    exact (setLIntegral_map hB hg hY).symm.trans (hint B hB).symm

end ProSto.Conditioning
