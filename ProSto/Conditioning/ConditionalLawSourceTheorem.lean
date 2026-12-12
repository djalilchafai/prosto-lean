import ProSto.Conditioning.ConditionalKernelOriginalSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Full conditional-law endpoint `loicond`, ch-conditionnement.tex:908–945.
The probability kernel comes from the rational-CDF/Radon–Nikodym/Stieltjes
source construction. It is shared by all tests on the original space. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- Source conditional law: existence, almost-sure uniqueness, bounded real
and unbounded nonnegative tests, and every integrable finite-dimensional
vector mean, on the original probability space. -/
theorem conditionalLaw_source_theorem
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y) :
    ∃ K : Kernel F E, IsMarkovKernel K ∧
      (P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K) ∧
      (∀ K' : Kernel F E, IsMarkovKernel K' →
        P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K' →
        ∀ᵐ y ∂P.map Y, K y = K' y) ∧
      (∀ φ : E → ℝ≥0∞, Measurable φ →
        P⁻[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          fun ω => ∫⁻ x, φ x ∂K (Y ω)) ∧
      (∀ φ : E → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          fun ω => ∫ x, φ x ∂K (Y ω)) ∧
      (∀ (n : ℕ) (φ : E → EuclideanSpace ℝ (Fin n)), StronglyMeasurable φ →
        Integrable (fun ω => φ (X ω)) P →
        (∀ᵐ y ∂P.map Y, Integrable φ (K y)) ∧
          P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
            fun ω => ∫ x, φ x ∂K (Y ω)) := by
  have hJ : Measurable (fun ω => (Y ω, X ω)) := hY.prodMk hX
  obtain ⟨K, hMark, hJoint, _⟩ :=
    loicond_standardBorel_exists (P.map (fun ω => (Y ω, X ω)))
  let : IsMarkovKernel K := hMark
  have hMarg : (P.map (fun ω => (Y ω, X ω))).map Prod.fst = P.map Y := by
    rw [Measure.map_map measurable_fst hJ]
    rfl
  rw [hMarg] at hJoint
  refine ⟨K, hMark, hJoint, ?_, ?_, ?_, ?_⟩
  · intro K' hMark' hJoint'
    let : IsMarkovKernel K' := hMark'
    have hu := loicond_standardBorel_unique
      (P.map (fun ω => (Y ω, X ω))) K K' (by rw [hMarg]; exact hJoint)
      (by rw [hMarg]; exact hJoint')
    rwa [hMarg] at hu
  · intro φ hφ
    exact conditionalKernel_original_condLExp P X Y hX hY K hJoint φ hφ
  · intro φ hφ hBound
    obtain ⟨C, hC⟩ := hBound
    have hInt : Integrable (fun ω => φ (X ω)) P :=
      Integrable.of_bound (hφ.comp hX).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun ω => hC (X ω))
    exact (conditionalKernel_original_integrable_mean P X Y hX hY K hJoint φ
      hφ.stronglyMeasurable hInt).2
  · intro n φ hφ hInt
    exact conditionalKernel_original_integrable_mean P X Y hX hY K hJoint φ hφ hInt

end ProSto.Conditioning
