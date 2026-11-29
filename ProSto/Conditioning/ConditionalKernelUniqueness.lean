import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Almost-everywhere uniqueness of a conditional probability kernel

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1129–1141.
The rectangle identities first give equality almost everywhere for each set
in a countable generating π-system. Countability collects these equalities on
one full-measure set; uniqueness of finite measures on the generating
π-system then gives equality of the kernels there. The existence and
construction of such a generator for the source space are explicit inputs.
-/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

/-- The source's uniqueness step, with the countable generating π-system
exposed as data. `hRect` is precisely equality of the two rectangle
disintegration integrals, not an equality of kernels. -/
theorem conditionalProbabilityKernel_unique_ae
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K K' : Kernel F E) [IsMarkovKernel K] [IsMarkovKernel K']
    (C : Set (Set E)) [Countable C]
    (hGen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C)
    (hRect : ∀ ⦃A : Set E⦄, MeasurableSet A →
      ∀ ⦃B : Set F⦄, MeasurableSet B →
        (∫⁻ y in B, K y A ∂ν) = ∫⁻ y in B, K' y A ∂ν) :
    ∀ᵐ y ∂ν, K y = K' y := by
  have hGeneratorMeas (A : C) : MeasurableSet (A : Set E) := by
    rw [hGen]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  have hEach (A : C) : (fun y => K y (A : Set E)) =ᵐ[ν]
      fun y => K' y (A : Set E) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (K.measurable_coe (hGeneratorMeas A))
      (K'.measurable_coe (hGeneratorMeas A))
    intro B hB hBfinite
    exact hRect (hGeneratorMeas A) hB
  have hAll : ∀ᵐ y ∂ν, ∀ A : C, K y (A : Set E) = K' y (A : Set E) := by
    rw [ae_all_iff]
    exact fun A => hEach A
  filter_upwards [hAll] with y hy
  have hAgree : ∀ A ∈ C, K y A = K' y A := by
    intro A hA
    exact hy ⟨A, hA⟩
  have hUniv : K y Set.univ = K' y Set.univ := by simp
  exact MeasureTheory.ext_of_generate_finite C hGen hPi hAgree hUniv

end ProSto.Conditioning
