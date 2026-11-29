import ProSto.Conditioning.SourceConditionalLawRealReduction

/-! The Borel coding step of the disintegration proof in
`ch-conditionnement.tex`, lines 1032–1038, on the original sample space. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace ProSto.Conditioning

variable {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]

/-- After coding X as a real random variable, *any* conditional law Q of
the coded variable that is supported on D at each point pulls back to a
conditional law of X. Its evaluation on A is Qᵧ(h(A)). -/
theorem source_reduce_conditional_law_via_supported_real_kernel
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (X : Ω → E)
    (hY : Measurable Y) (hX : Measurable X)
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D)
    (Q : Kernel F ℝ) [IsMarkovKernel Q] (hQD : ∀ y, Q y D = 1)
    (hQ : P.map (fun ω => (Y ω, (h (X ω) : ℝ))) = (P.map Y) ⊗ₘ Q) :
    ∃ K : Kernel F E, IsMarkovKernel K ∧
      (∀ (y : F) (A : Set E), MeasurableSet A →
        K y A = Q y ((fun x => (h x : ℝ)) '' A)) ∧
      P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K := by
  let K := conditionalKernelOnSupport Q D hD h
  let _ : IsMarkovKernel K := conditionalKernelOnSupport_isMarkovKernel Q D hD h hQD
  let f := supportCoordinate D h
  have hf : MeasurableEmbedding f := supportCoordinate_measurableEmbedding D hD h
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hZ : Measurable (fun ω => (h (X ω) : ℝ)) := hf.measurable.comp hX
  have hK (y : F) (A : Set E) (hA : MeasurableSet A) : K y A = Q y (f '' A) :=
    conditionalKernelOnSupport_apply Q D hD h y hA
  refine ⟨K,inferInstance,hK,?_⟩
  apply Measure.ext_prod
  intro B A hB hA
  have hrect : P.map (fun ω => (Y ω, X ω)) (B ×ˢ A) =
      P.map (fun ω => (Y ω, (h (X ω) : ℝ))) (B ×ˢ (f '' A)) := by
    rw [Measure.map_apply (hY.prodMk hX) (hB.prod hA),
      Measure.map_apply (hY.prodMk hZ) (hB.prod (hf.measurableSet_image' hA))]
    congr 1
    ext ω
    change (Y ω ∈ B ∧ X ω ∈ A) ↔ Y ω ∈ B ∧ f (X ω) ∈ f '' A
    simp only [Set.mem_image, hf.injective.eq_iff, exists_eq_right]
  rw [hrect,hQ,Measure.compProd_apply_prod hB (hf.measurableSet_image' hA),
    Measure.compProd_apply_prod hB hA]
  exact setLIntegral_congr_fun hB (fun y _ => (hK y A hA).symm)

/-- A supported real conditional law exists for every Borel coding and
every chosen fallback point in its image. All laws here are pushforwards of
the original variables. -/
theorem source_borel_coding_conditional_laws
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (X : Ω → E)
    (hY : Measurable Y) (hX : Measurable X)
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D) (z₀ : D) :
    let ρ := P.map (fun ω => (Y ω, (h (X ω) : ℝ)))
    IsProbabilityMeasure ρ ∧
      ∃ (Q : Kernel F ℝ) (K : Kernel F E), IsMarkovKernel Q ∧ IsMarkovKernel K ∧
        ρ = (P.map Y) ⊗ₘ Q ∧ (∀ y, Q y D = 1) ∧
        (∀ (y : F) (A : Set E), MeasurableSet A →
          K y A = Q y ((fun x => (h x : ℝ)) '' A)) ∧
        P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K := by
  intro ρ
  have hZ : Measurable (fun ω => (h (X ω) : ℝ)) :=
    measurable_subtype_coe.comp (h.measurable.comp hX)
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hZ).aemeasurable).mpr inferInstance
  have hsup : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0 := by
    change P.map (fun ω => (Y ω, (h (X ω) : ℝ))) _ = 0
    rw [Measure.map_apply (hY.prodMk hZ) (MeasurableSet.univ.prod hD.compl)]
    have hno : (fun ω => (Y ω, (h (X ω) : ℝ))) ⁻¹' ((Set.univ : Set F) ×ˢ Dᶜ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun ω hω => hω.2 (h (X ω)).2)
    rw [hno,measure_empty]
  have hmarg : jointFirstMarginal ρ = P.map Y := by
    change (P.map (fun ω => (Y ω, (h (X ω) : ℝ)))).map Prod.fst = P.map Y
    rw [Measure.map_map measurable_fst (hY.prodMk hZ)]
    rfl
  let Q := supportModifiedConditionalKernel ρ z₀ D hD
  let _ : IsMarkovKernel Q := supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD
  have hall : ∀ y, Q y D = 1 := supportModifiedConditionalKernel_apply_D ρ z₀ D hD z₀.2
  have hQ : ρ = (P.map Y) ⊗ₘ Q := by
    rw [← hmarg]
    exact (supportModifiedConditionalKernel_compProd_eq ρ z₀ D hD hsup).symm
  obtain ⟨K,hK,hKA,hjoint⟩ :=
    source_reduce_conditional_law_via_supported_real_kernel P Y X hY hX D hD h Q hall hQ
  exact ⟨inferInstance,Q,K,inferInstance,hK,hQ,hall,hKA,hjoint⟩

/-- The standard Borel hypothesis supplies a Borel image, a bimeasurable
bijection, and a point in that image. Nonemptiness follows from the original
probability space and the random variable X. -/
theorem source_original_space_borel_coding [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) :
    ∃ (D : Set ℝ), MeasurableSet D ∧ ∃ (_ : E ≃ᵐ D), Nonempty D := by
  obtain ⟨D,hD,⟨h⟩⟩ := exists_subset_real_measurableEquiv E
  exact ⟨D,hD,h,⟨h (X (Classical.choice (nonempty_of_isProbabilityMeasure P)))⟩⟩

end ProSto.Conditioning
