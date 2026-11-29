import ProSto.Conditioning.ConditionalKernelTransportToSupport

/-! The support repair and return to the original random variable in
ch-conditionnement.tex, lines 1113–1125. The input specifies the chosen
Borel coding; the real and transported kernels are the constructed ones. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning

/-- Support of the original coded observation forces almost-everywhere
support of the real conditional law. The two specified branches repair its
exceptional sections, preserve its joint law, and yield the original
setwise disintegration through the bimeasurable coding. -/
theorem source_original_conditional_support_repair_and_transport
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F)
    (hX : Measurable X) (hY : Measurable Y)
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D) (z₀ : D) :
    let Z := fun ω => (h (X ω) : ℝ)
    let ρ := P.map (fun ω => (Y ω,Z ω))
    let _ : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff
        (hY.prodMk (measurable_subtype_coe.comp (h.measurable.comp hX))).aemeasurable).mpr inferInstance
    let ν := P.map Y
    let Q := conditionalProbabilityKernel ρ z₀
    let N := {y | Q y D < 1}
    let QD := supportModifiedConditionalKernel ρ z₀ D hD
    let K := transportedConditionalKernel ρ z₀ D hD h
    (∀ᵐ ω ∂P, Z ω ∈ D) ∧
    ρ (univ ×ˢ Dᶜ) = 0 ∧ (∫⁻ y, Q y Dᶜ ∂ν) = 0 ∧
    (∀ᵐ y ∂ν, Q y D = 1) ∧ MeasurableSet N ∧ ν N = 0 ∧
    IsMarkovKernel QD ∧ (∀ y ∈ N, QD y = Measure.dirac (z₀ : ℝ)) ∧
    (∀ y ∉ N, QD y = Q y) ∧ QD =ᵐ[ν] Q ∧ (∀ y, QD y D = 1) ∧
    ρ = ν ⊗ₘ Q ∧ ρ = ν ⊗ₘ QD ∧ IsMarkovKernel K ∧
    (∀ y (A : Set E), MeasurableSet A → K y A = QD y ((fun x => (h x : ℝ)) '' A)) ∧
    ∀ (A : Set E) (B : Set F), MeasurableSet A → MeasurableSet B →
      P {ω | X ω ∈ A ∧ Y ω ∈ B} = ∫⁻ y in B, K y A ∂ν := by
  intro Z ρ hρ ν Q N QD K
  let _ : IsProbabilityMeasure ρ := hρ
  have hZ : Measurable Z := measurable_subtype_coe.comp (h.measurable.comp hX)
  have hp := hY.prodMk hZ
  have hν : jointFirstMarginal ρ = ν := by
    change (P.map (fun ω => (Y ω,Z ω))).map Prod.fst = P.map Y
    rw [Measure.map_map measurable_fst hp]
    rfl
  have hs : ρ (univ ×ˢ Dᶜ) = 0 := by
    rw [show ρ = P.map (fun ω => (Y ω,Z ω)) from rfl,
      Measure.map_apply hp (MeasurableSet.univ.prod hD.compl)]
    have he : (fun ω => (Y ω,Z ω)) ⁻¹' (univ ×ˢ Dᶜ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun ω hω => hω.2 (h (X ω)).2)
    rw [he,measure_empty]
  have hN : ν N = 0 := hν ▸ conditionalKernelSupportException_null ρ z₀ D hD hs
  have hgood (y : F) (hy : y ∉ N) : QD y = Q y := by
    classical
    exact ite_eq_right hy
  have hDlaw : ρ = ν ⊗ₘ QD := hν ▸ (supportModifiedConditionalKernel_compProd_eq ρ z₀ D hD hs).symm
  have hK (y : F) (A : Set E) (hA : MeasurableSet A) :
      K y A = QD y ((fun x => (h x : ℝ)) '' A) := transportedConditionalKernel_apply ρ z₀ D hD h y hA
  let _ : IsMarkovKernel QD := supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  refine ⟨Filter.Eventually.of_forall (fun ω => (h (X ω)).2),hs,
    hν ▸ lintegral_conditionalKernel_compl_eq_zero ρ z₀ D hD hs,
    hν ▸ ae_conditionalKernel_mass_eq_one ρ z₀ D hD hs,
    measurable_conditionalKernelSupportException ρ z₀ D hD,hN,inferInstance,
    fun y hy => ?_,hgood,(measure_eq_zero_iff_ae_notMem.mp hN).mono hgood,
    supportModifiedConditionalKernel_apply_D ρ z₀ D hD z₀.2,
    hν ▸ jointMeasure_eq_firstMarginal_compProd ρ z₀,hDlaw,
    transportedConditionalKernel_isMarkovKernel ρ z₀ D hD z₀.2 h,hK,?_⟩
  · classical
    exact ite_eq_left hy
  · intro A B hA hB
    let f := supportCoordinate D h
    have hf : MeasurableEmbedding f := supportCoordinate_measurableEmbedding D hD h
    have hIm := hf.measurableSet_image' hA
    calc
      _ = ρ (B ×ˢ (f '' A)) := by
        rw [show ρ = P.map (fun ω => (Y ω,Z ω)) from rfl,Measure.map_apply hp (hB.prod hIm)]
        congr 1
        ext ω
        change (X ω ∈ A ∧ Y ω ∈ B) ↔ Y ω ∈ B ∧ f (X ω) ∈ f '' A
        rw [hf.injective.mem_set_image]
        exact and_comm
      _ = ∫⁻ y in B, QD y (f '' A) ∂ν := by rw [hDlaw, Measure.compProd_apply_prod hB hIm]
      _ = _ := setLIntegral_congr_fun hB (fun y _ => (hK y A hA).symm)

end ProSto.Conditioning
