import ProSto.Conditioning.ConditionalKernelUnboundedExpectation

/-! Pull the source-constructed conditional law back to the original
probability space in `loicond`, ch-conditionnement.tex:908–945. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The unbounded nonnegative conditional identity on the original space. -/
theorem conditionalKernel_original_condLExp
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K)
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    P⁻[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => ∫⁻ x, φ x ∂K (Y ω) := by
  have hJ : Measurable (fun ω => (Y ω, X ω)) := hY.prodMk hX
  have hYm : Measurable[MeasurableSpace.comap Y inferInstance] Y :=
    measurable_iff_comap_le.mpr le_rfl
  have hg := measurable_conditionalKernel_lintegral K φ hφ
  apply Filter.EventuallyEq.symm
  apply ae_eq_condLExp (hm := hY.comap_le) P (fun ω => φ (X ω)) (hg.comp hYm)
  intro s hs
  obtain ⟨T, hT, rfl⟩ := hs
  have hT' : MeasurableSet ((Prod.fst : F × E → F) ⁻¹' T) := hT.preimage measurable_fst
  calc
    (∫⁻ ω in Y ⁻¹' T, (∫⁻ x, φ x ∂K (Y ω)) ∂P) =
        ∫⁻ p in Prod.fst ⁻¹' T, (∫⁻ x, φ x ∂K p.1)
          ∂P.map (fun ω => (Y ω, X ω)) :=
      (setLIntegral_map hT' (hg.comp measurable_fst) hJ).symm
    _ = ∫⁻ p in Prod.fst ⁻¹' T, φ p.2 ∂P.map (fun ω => (Y ω, X ω)) := by
      rw [hJoint]
      exact (conditionalKernel_positive_integral_characterization (P.map Y) K hT φ hφ).symm
    _ = ∫⁻ ω in Y ⁻¹' T, φ (X ω) ∂P :=
      setLIntegral_map hT' (hφ.comp measurable_snd) hJ

/-- Integrable vector tests, including the source final Rⁿ conditional mean,
on the original probability space. -/
theorem conditionalKernel_original_integrable_mean
    {Ω F E B : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K)
    (φ : E → B) (hφ : StronglyMeasurable φ) (hInt : Integrable (fun ω => φ (X ω)) P) :
    (∀ᵐ y ∂P.map Y, Integrable φ (K y)) ∧
      P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun ω => ∫ x, φ x ∂K (Y ω) := by
  have hJ : Measurable (fun ω => (Y ω, X ω)) := hY.prodMk hX
  have hMP : MeasurePreserving (fun ω => (Y ω, X ω)) P
      (P.map (fun ω => (Y ω, X ω))) := ⟨hJ, rfl⟩
  have hφProd : StronglyMeasurable (fun p : F × E => φ p.2) :=
    hφ.comp_measurable measurable_snd
  have hIntJoint : Integrable (fun p : F × E => φ p.2)
      (P.map (fun ω => (Y ω, X ω))) :=
    (hMP.integrable_comp hφProd.aestronglyMeasurable).mp hInt
  have hIntComp : Integrable (fun p : F × E => φ p.2) ((P.map Y) ⊗ₘ K) := by
    rwa [← hJoint]
  obtain ⟨hFiber, hCE⟩ := conditionalKernel_integrable_vector_expectation
    (P.map Y) K φ hφ hIntComp
  have hg : StronglyMeasurable (fun y => ∫ x, φ x ∂K y) := hφ.integral_kernel
  have hgJoint : Integrable (fun p : F × E => ∫ x, φ x ∂K p.1)
      (P.map (fun ω => (Y ω, X ω))) := by
    rw [hJoint]
    exact integrable_condExp.congr hCE
  have hgOriginal : Integrable (fun ω => ∫ x, φ x ∂K (Y ω)) P :=
    (hMP.integrable_comp (hg.comp_measurable measurable_fst).aestronglyMeasurable).mpr hgJoint
  refine ⟨hFiber, ?_⟩
  have hYm : Measurable[MeasurableSpace.comap Y inferInstance] Y :=
    measurable_iff_comap_le.mpr le_rfl
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hInt
    (fun _ _ _ => hgOriginal.integrableOn) ?_ (hg.comp_measurable hYm).aestronglyMeasurable
  intro s hs _
  obtain ⟨T, hT, rfl⟩ := hs
  have hT' : MeasurableSet ((Prod.fst : F × E → F) ⁻¹' T) := hT.preimage measurable_fst
  calc
    (∫ ω in Y ⁻¹' T, (∫ x, φ x ∂K (Y ω)) ∂P) =
        ∫ p in Prod.fst ⁻¹' T, (∫ x, φ x ∂K p.1)
          ∂P.map (fun ω => (Y ω, X ω)) :=
      (setIntegral_map hT' (hg.comp_measurable measurable_fst).aestronglyMeasurable hJ.aemeasurable).symm
    _ = ∫ p in Prod.fst ⁻¹' T, φ p.2 ∂P.map (fun ω => (Y ω, X ω)) := by
      rw [hJoint]
      calc
        _ = ∫ p in Prod.fst ⁻¹' T,
              ((P.map Y) ⊗ₘ K)[(fun p : F × E => φ p.2) |
                MeasurableSpace.comap Prod.fst inferInstance] p ∂((P.map Y) ⊗ₘ K) :=
          setIntegral_congr_ae hT' (hCE.symm.mono fun p hp _ => hp)
        _ = _ := setIntegral_condExp measurable_fst.comap_le hIntComp ⟨T, hT, rfl⟩
    _ = ∫ ω in Y ⁻¹' T, φ (X ω) ∂P :=
      setIntegral_map hT' hφProd.aestronglyMeasurable hJ.aemeasurable

end ProSto.Conditioning
