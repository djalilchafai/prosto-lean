import ProSto.Conditioning.ConditionalKernelStandardBorelAssembly
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! Unbounded nonnegative tests for the source conditional law `loicond`,
ch-conditionnement.tex:908–945,1145–1162. The kernel is the source-constructed
one; its event-integral characterization identifies an actual conditional
Lebesgue expectation, including the value infinity. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The conditional expectation of any nonnegative observable, without an
integrability or boundedness restriction. -/
theorem conditionalKernel_eq_condLExp
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    (ν ⊗ₘ K)⁻[(fun p : F × E => φ p.2) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν ⊗ₘ K]
        fun p => ∫⁻ x, φ x ∂K p.1 := by
  have hm : MeasurableSpace.comap (Prod.fst : F × E → F) inferInstance ≤
      (inferInstance : MeasurableSpace (F × E)) := measurable_fst.comap_le
  have hfst : Measurable[MeasurableSpace.comap (Prod.fst : F × E → F) inferInstance]
      (Prod.fst : F × E → F) := by
    exact measurable_iff_comap_le.mpr le_rfl
  apply Filter.EventuallyEq.symm
  apply ae_eq_condLExp (hm := hm) (ν ⊗ₘ K) (fun p : F × E => φ p.2)
    ((measurable_conditionalKernel_lintegral K φ hφ).comp hfst)
  intro s hs
  obtain ⟨B, hB, rfl⟩ := hs
  exact (conditionalKernel_positive_integral_characterization ν K hB φ hφ).symm

/-- Source-constructed kernels handle unbounded nonnegative real tests, with
extended expectations retaining any infinite value. -/
theorem conditionalKernel_nonnegative_real_expectation
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → ℝ) (hφ : Measurable φ) (_hNonneg : ∀ x, 0 ≤ φ x) :
    (ν ⊗ₘ K)⁻[(fun p : F × E => ENNReal.ofReal (φ p.2)) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν ⊗ₘ K]
        fun p => ∫⁻ x, ENNReal.ofReal (φ x) ∂K p.1 :=
  conditionalKernel_eq_condLExp ν K (fun x => ENNReal.ofReal (φ x)) (ENNReal.measurable_ofReal.comp hφ)

/-- Integrable vector observables have conditional means given by the same
source kernel. Fubini also proves that the kernel means exist almost surely. -/
theorem conditionalKernel_integrable_vector_expectation
    {F E B : Type*} [MeasurableSpace F] [MeasurableSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → B) (hφ : StronglyMeasurable φ)
    (hInt : Integrable (fun p : F × E => φ p.2) (ν ⊗ₘ K)) :
    (∀ᵐ y ∂ν, Integrable φ (K y)) ∧
    (ν ⊗ₘ K)[(fun p : F × E => φ p.2) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν ⊗ₘ K]
        fun p => ∫ x, φ x ∂K p.1 := by
  obtain ⟨hFiber, hNorm⟩ := (Measure.integrable_compProd_iff hInt.1).mp hInt
  refine ⟨hFiber, ?_⟩
  have hm : MeasurableSpace.comap (Prod.fst : F × E → F) inferInstance ≤
      (inferInstance : MeasurableSpace (F × E)) := measurable_fst.comap_le
  have hfst : Measurable[MeasurableSpace.comap (Prod.fst : F × E → F) inferInstance]
      (Prod.fst : F × E → F) := measurable_iff_comap_le.mpr le_rfl
  have hg : StronglyMeasurable (fun y => ∫ x, φ x ∂K y) := hφ.integral_kernel
  have hgInt : Integrable (fun y => ∫ x, φ x ∂K y) ν := by
    apply hNorm.mono' hg.aestronglyMeasurable
    filter_upwards with y
    exact norm_integral_le_integral_norm _
  have hgMap : Integrable (fun y => ∫ x, φ x ∂K y) ((ν ⊗ₘ K).map Prod.fst) := by
    change Integrable (fun y => ∫ x, φ x ∂K y) (ν ⊗ₘ K).fst
    rwa [Measure.fst_compProd]
  have hgProd : Integrable (fun p : F × E => ∫ x, φ x ∂K p.1) (ν ⊗ₘ K) :=
    hgMap.comp_measurable measurable_fst
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hInt
    (fun _ _ _ => hgProd.integrableOn) ?_ (hg.comp_measurable hfst).aestronglyMeasurable
  intro s hs _
  obtain ⟨T, hT, rfl⟩ := hs
  have heq : (Prod.fst : F × E → F) ⁻¹' T = T ×ˢ (Set.univ : Set E) := by
    ext p
    simp
  rw [heq]
  rw [Measure.setIntegral_compProd hT MeasurableSet.univ hgProd.integrableOn,
    Measure.setIntegral_compProd hT MeasurableSet.univ hInt.integrableOn]
  simp

end ProSto.Conditioning
