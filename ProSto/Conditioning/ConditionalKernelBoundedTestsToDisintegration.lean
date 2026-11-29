import ProSto.Conditioning.ConditionalKernelTestsToDisintegration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! Bounded real conditional tests alone imply actual joint disintegration on
 the original probability space. No joint factorization is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem conditionalKernel_joint_of_bounded_real_tests
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hTest : ∀ φ : E → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
      P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun ω => ∫ x, φ x ∂K (Y ω)) :
    P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K := by
  apply conditionalKernel_joint_of_indicator_condLExp P X Y hX hY K
  intro A hA
  let φ : E → ℝ := A.indicator (fun _ => 1)
  have hb : ∀ x, ‖φ x‖ ≤ (1 : ℝ) := by
    intro x
    by_cases hx : x ∈ A <;> simp [φ, hx]
  have hi : Integrable (fun ω => φ (X ω)) P :=
    Integrable.of_bound ((measurable_const.indicator hA).comp hX).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => hb (X ω))
  have hn : 0 ≤ᵐ[P] (fun ω => φ (X ω)) := Eventually.of_forall fun ω => by
    by_cases hx : X ω ∈ A <;> simp [φ, hx]
  have he : (fun ω => ENNReal.ofReal (φ (X ω))) =
      (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) := by
    funext ω
    by_cases hx : X ω ∈ A <;> simp [φ, hx]
  have hc := condLExp_ofReal (MeasurableSpace.comap Y inferInstance) hi hn
  rw [he] at hc
  have ht := hTest φ (measurable_const.indicator hA) ⟨1, hb⟩
  filter_upwards [hc, ht] with ω hc ht
  rw [hc, ht]
  change ENNReal.ofReal (∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂K (Y ω)) = K (Y ω) A
  rw [integral_indicator_const 1 hA, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_toReal (measure_ne_top (K (Y ω)) A)

theorem conditionalKernel_joint_iff_bounded_real_tests
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K] :
    P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K ↔
      ∀ φ : E → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          fun ω => ∫ x, φ x ∂K (Y ω) := by
  constructor
  · intro hj φ hφ hb
    obtain ⟨C, hC⟩ := hb
    have hi : Integrable (fun ω => φ (X ω)) P :=
      Integrable.of_bound (hφ.comp hX).aestronglyMeasurable C
        (Eventually.of_forall fun ω => hC (X ω))
    exact (conditionalKernel_original_integrable_mean P X Y hX hY K hj φ
      hφ.stronglyMeasurable hi).2
  · exact conditionalKernel_joint_of_bounded_real_tests P X Y hX hY K

end ProSto.Conditioning
