import ProSto.Conditioning.ConditionalKernelUniqueness
import ProSto.Basics.SourceEuclideanBorelPiSystem
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Uniqueness in ch-conditionnement.tex, lines 1129–1141. The common
exceptional set is the union of disagreements on a countable determining
family, and the conclusion compares the measures on all Borel sets at once. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning
variable {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]

/-- The measures in a pair of probability kernels agree away from one
measurable null set, given equality of every restricted integral.
The input generator allows arbitrary countably generated target spaces. -/
theorem source_disintegration_common_null_set
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K K' : Kernel F E) [IsMarkovKernel K] [IsMarkovKernel K']
    (C : Set (Set E)) (hCount : C.Countable)
    (hGen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C) (hPi : IsPiSystem C)
    (hRect : ∀ A : Set E, MeasurableSet A → ∀ B : Set F, MeasurableSet B →
      (∫⁻ y in B, K y A ∂ν) = ∫⁻ y in B, K' y A ∂ν) :
    (∀ A : Set E, MeasurableSet A → ∀ᵐ y ∂ν, K y A = K' y A) ∧
    ∃ N : Set F, MeasurableSet N ∧ ν N = 0 ∧
      N = ⋃ A : C, {y | K y (A : Set E) ≠ K' y (A : Set E)} ∧
      ∀ y ∉ N, K y = K' y := by
  let _ : Countable C := hCount.to_subtype
  have hEach (A : Set E) (hA : MeasurableSet A) : ∀ᵐ y ∂ν, K y A = K' y A := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (K.measurable_coe hA) (K'.measurable_coe hA)
    exact fun B hB _ => hRect A hA B hB
  have hm (A : C) : MeasurableSet (A : Set E) := by
    rw [hGen]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  let N := ⋃ A : C, {y | K y (A : Set E) ≠ K' y (A : Set E)}
  refine ⟨hEach,N,MeasurableSet.iUnion (fun A =>
    (measurableSet_eq_fun (K.measurable_coe (hm A)) (K'.measurable_coe (hm A))).compl),?_,rfl,?_⟩
  · exact measure_iUnion_null fun A => ae_iff.mp (hEach _ (hm A))
  · intro y hy
    refine MeasureTheory.ext_of_generate_finite C hGen hPi (fun A hA => ?_) (by simp)
    by_contra h
    exact hy (mem_iUnion.mpr ⟨⟨A,hA⟩,h⟩)

/-- The course's original random-variable formulation. A standard Borel
target supplies its own countable generating π-system. Both disintegrations
represent probabilities of events involving the same original X and Y. -/
theorem source_original_disintegration_kernels_unique
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F)
    (_hX : Measurable X) (hY : Measurable Y)
    (K K' : Kernel F E) [IsMarkovKernel K] [IsMarkovKernel K']
    (hK : ∀ (A : Set E), MeasurableSet A → ∀ (B : Set F), MeasurableSet B →
      P {ω | X ω ∈ A ∧ Y ω ∈ B} = ∫⁻ y in B, K y A ∂P.map Y)
    (hK' : ∀ (A : Set E), MeasurableSet A → ∀ (B : Set F), MeasurableSet B →
      P {ω | X ω ∈ A ∧ Y ω ∈ B} = ∫⁻ y in B, K' y A ∂P.map Y) :
    (∀ᵐ y ∂P.map Y, K y = K' y) ∧
    ∃ N : Set F, MeasurableSet N ∧ P.map Y N = 0 ∧
      ∀ y ∉ N, ∀ A : Set E, K y A = K' y A := by
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let := upgradeStandardBorel E
  let C := ProSto.Basics.sourceCountableBorelPiSystem E
  have hgen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C :=
    (eq_borel_upgradeStandardBorel E).trans (ProSto.Basics.sourceCountableBorelPiSystem_generateFrom E)
  obtain ⟨_,N,hN,hN0,_,h⟩ := source_disintegration_common_null_set (P.map Y) K K' C
    (ProSto.Basics.sourceCountableBorelPiSystem_countable E) hgen
    (ProSto.Basics.sourceCountableBorelPiSystem_isPiSystem E)
    (fun A hA B hB => (hK A hA B hB).symm.trans (hK' A hA B hB))
  have hag : ∀ᵐ y ∂P.map Y, y ∉ N := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hN0
  refine ⟨hag.mono (fun y hy => h y hy),
    N,hN,hN0,fun y hy A => congrArg (fun m : Measure E => m A) (h y hy)⟩

end ProSto.Conditioning
