import ProSto.Basics.StableLevyOriginalLargeJumpDefinitions
import ProSto.Basics.StableLevyRareJumpMarkLaw

/-! Exact original-law thinning: a zeroed large increment is the sum of
its atom at zero and the actual unnormalized restricted scaled law.
This includes zero conditioning mass, with no conditional-law contract. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalLargeTransformLaw (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : Measure ℝ :=
  μ.map (stableLevyOriginalLargeTransform a ε n)

instance stableLevyOriginalLargeTransformLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : IsProbabilityMeasure (stableLevyOriginalLargeTransformLaw μ a ε n) := by
  unfold stableLevyOriginalLargeTransformLaw
  infer_instance

theorem stableLevyOriginalLargeTransformLaw_mixture (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    stableLevyOriginalLargeTransformLaw μ a ε n =
      μ ((stableLevyLargeJumpEvent (a n) ε)ᶜ) • Measure.dirac 0+
        (stableLevyLargeJumpMarkFiniteMeasure μ a ε n : Measure ℝ) := by
  let A := stableLevyLargeJumpEvent (a n) ε
  have hA : MeasurableSet A := stableLevyLargeJumpEvent_measurable _ _
  have hS : MeasurableSet {x : ℝ | ε < |x|} := by measurability
  ext s hs
  rw [stableLevyOriginalLargeTransformLaw,Measure.map_apply
    (stableLevyOriginalLargeTransform_measurable a ε n) hs,Measure.add_apply,
    Measure.smul_apply,smul_eq_mul]
  change μ ((stableLevyOriginalLargeTransform a ε n) ⁻¹' s) =
    μ Aᶜ*Measure.dirac 0 s+((μ.map (fun x => x/a n)).restrict {x : ℝ | ε < |x|}) s
  rw [Measure.restrict_apply hs,Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => x/a n)) (hs.inter hS)]
  have hpre : (fun x : ℝ => x/a n) ⁻¹' (s ∩ {x : ℝ | ε < |x|}) =
      (fun x : ℝ => x/a n) ⁻¹' s ∩ A := rfl
  rw [hpre]
  by_cases hz : (0 : ℝ) ∈ s
  · have he : (stableLevyOriginalLargeTransform a ε n) ⁻¹' s =
        ((fun x : ℝ => x/a n) ⁻¹' s ∩ A) ∪ Aᶜ := by
      ext x
      by_cases hx : x ∈ A <;> simp [stableLevyOriginalLargeTransform,A,Set.indicator_apply,hx,hz]
    rw [he,measure_union (disjoint_compl_right.mono_left inter_subset_right) hA.compl]
    simp [hz,add_comm]
  · have he : (stableLevyOriginalLargeTransform a ε n) ⁻¹' s =
        ((fun x : ℝ => x/a n) ⁻¹' s ∩ A) := by
      ext x
      by_cases hx : x ∈ A <;> simp [stableLevyOriginalLargeTransform,A,Set.indicator_apply,hx,hz]
    rw [he]
    simp [hz]

end ProSto.Basics
