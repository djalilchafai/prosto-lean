import ProSto.Basics.StableLevyCadlagCylindricalSpace
import ProSto.Basics.StableLevyCanonicalProcessModel
import ProSto.Basics.StableLevyOriginalWalkCadlag

/-! Actual trajectory random variables and probability laws on the càdlàg
cylindrical measurable space. No trajectory weak limit or identification
with a Skorokhod Borel space is asserted in this stage. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCanonicalTrajectory (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z : ℕ → ℝ) : StableLevyCadlagPath :=
  ⟨fun t => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 t z,
    stableLevyCanonicalProcess_isCadlag α p hα hα2 hp0 hp1 z⟩

theorem stableLevyCanonicalTrajectory_measurable (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable (stableLevyCanonicalTrajectory α p hα hα2 hp0 hp1) :=
  (stableLevyCadlagPath_measurable_iff _).mpr
    (stableLevyCanonicalProcess_measurable α p hα hα2 hp0 hp1)

def stableLevyCanonicalTrajectoryLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure StableLevyCadlagPath :=
  (stableLevyCanonicalLaw α p hα hα2 hp0 hp1).map (stableLevyCanonicalTrajectory α p hα hα2 hp0 hp1)

instance stableLevyCanonicalTrajectoryLaw_probability (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (stableLevyCanonicalTrajectoryLaw α p hα hα2 hp0 hp1) :=
  by unfold stableLevyCanonicalTrajectoryLaw; infer_instance

theorem stableLevyCanonicalTrajectoryLaw_eval (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    HasLaw (fun x : StableLevyCadlagPath => x.val t)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 t)
      (stableLevyCanonicalTrajectoryLaw α p hα hα2 hp0 hp1) := by
  refine ⟨(stableLevyCadlagPath_eval_measurable t).aemeasurable,?_⟩
  rw [stableLevyCanonicalTrajectoryLaw,Measure.map_map (stableLevyCadlagPath_eval_measurable t)
    (stableLevyCanonicalTrajectory_measurable α p hα hα2 hp0 hp1)]
  exact (stableLevyCadlagProcess_hasLaw α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero
    stableLevyCanonicalDenseTimes_dense t).map_eq

def stableLevyOriginalTrajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : StableLevyCadlagPath :=
  ⟨fun t => stableLevyOriginalWalk X μ a n t ω,stableLevyOriginalWalk_isCadlag X μ a n ω⟩

theorem stableLevyOriginalTrajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalTrajectory X μ a n) :=
  (stableLevyCadlagPath_measurable_iff _).mpr (stableLevyOriginalWalk_measurable X hm μ a n)

def stableLevyOriginalTrajectoryLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) : Measure StableLevyCadlagPath :=
  P.map (stableLevyOriginalTrajectory X μ a n)

theorem stableLevyOriginalTrajectoryLaw_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (stableLevyOriginalTrajectoryLaw P X μ a n) :=
  by unfold stableLevyOriginalTrajectoryLaw; infer_instance

end ProSto.Basics
