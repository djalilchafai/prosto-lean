import ProSto.Basics.StableLevyLocalJ1SeparableMeasurable
import ProSto.Basics.StableLevyOriginalStepFiniteHorizonCorrectedCompanion

/-! Original-space compensated step walks and the actual canonical Levy
process, as Borel random variables in the integral local J1 metric. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalLocalJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : StableLevyLocalJ1Path :=
  ⟨fun t => stableLevyOriginalWalk X μ a n t ω,stableLevyOriginalWalk_isCadlag X μ a n ω⟩

def stableLevyCanonicalLocalJ1Trajectory (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ → ℝ) : StableLevyLocalJ1Path :=
  ⟨fun t => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 t z,
    stableLevyCanonicalProcess_isCadlag α p hα hα2 hp0 hp1 z⟩

theorem stableLevyOriginalLocalJ1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalLocalJ1Trajectory X μ a n) :=
  stableLevyLocalJ1Path_measurable_of_coordinates _ (stableLevyOriginalWalk_measurable X hm μ a n)

theorem stableLevyCanonicalLocalJ1Trajectory_measurable (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable (stableLevyCanonicalLocalJ1Trajectory α p hα hα2 hp0 hp1) :=
  stableLevyLocalJ1Path_measurable_of_coordinates _ (stableLevyCanonicalProcess_measurable α p hα hα2 hp0 hp1)

theorem stableLevyOriginalLocalJ1Trajectory_restriction {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (ω : Ω) (T : ℝ≥0) :
    stableLevyLocalJ1Restriction (stableLevyOriginalLocalJ1Trajectory X μ a n ω) T =
      stableLevyOriginalJ1Trajectory X μ a n T ω := rfl

theorem stableLevyCanonicalLocalJ1Trajectory_restriction (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ → ℝ) (T : ℝ≥0) :
    stableLevyLocalJ1Restriction (stableLevyCanonicalLocalJ1Trajectory α p hα hα2 hp0 hp1 z) T =
      stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T z := rfl

end ProSto.Basics
