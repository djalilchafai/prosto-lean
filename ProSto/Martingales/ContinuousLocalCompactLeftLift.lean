import ProSto.Martingales.ContinuousLocalPhysicalDyadicLeftProcesses
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Ambient-measurable compact-path lifts of actual finite left processes.
Only ambient measurability is asserted for this null-modified lift; original
adaptedness remains that of the actual finite sums. No F0 completion or raw
filtration equality is inferred from AE path equality. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_continuityBadSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) : Set Ω :=
  Classical.choose (exists_measurable_superset_of_null (ae_iff.mp hc))

lemma continuousLocal_continuityBadSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    MeasurableSet (continuousLocal_continuityBadSet P M hc) :=
  (Classical.choose_spec (exists_measurable_superset_of_null (ae_iff.mp hc))).2.1

lemma continuousLocal_continuityBadSet_null {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    P (continuousLocal_continuityBadSet P M hc)=0 :=
  (Classical.choose_spec (exists_measurable_superset_of_null (ae_iff.mp hc))).2.2

lemma continuousLocal_good_continuous {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (ω : Ω) (hω : ω ∉ continuousLocal_continuityBadSet P M hc) : Continuous (fun t => M t ω) := by
  by_contra hbad
  exact hω ((Classical.choose_spec (exists_measurable_superset_of_null (ae_iff.mp hc))).1 hbad)

def continuousLocal_compactLeftLift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T n : ℕ) (ω : Ω) : C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) := by
  classical
  exact if hω : ω ∈ continuousLocal_continuityBadSet P M hc then 0 else
    ⟨fun t => continuousLocal_physicalLeftProcess M T n t ω,
      (continuousLocal_simpleLeftSum_continuous M (continuousLocal_physicalDyadicTime n)
        (T*(2 : ℕ)^n) ω (continuousLocal_good_continuous P M hc ω hω)).comp continuous_subtype_val⟩

lemma continuousLocal_compactLeftLift_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T n : ℕ) : ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) (T : ℝ≥0),
      continuousLocal_compactLeftLift P M hc T n ω t=continuousLocal_physicalLeftProcess M T n t ω := by
  have hne : ∀ᵐ ω ∂P, ω ∉ continuousLocal_continuityBadSet P M hc := by
    apply ae_iff.mpr
    simpa using continuousLocal_continuityBadSet_null P M hc
  filter_upwards [hne] with ω hω
  intro t
  simp [continuousLocal_compactLeftLift,hω]
  rfl

lemma continuousLocal_physicalLeftProcess_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t)) (T n : ℕ) (t : ℝ≥0) :
    Measurable (continuousLocal_physicalLeftProcess M T n t) := by
  unfold continuousLocal_physicalLeftProcess continuousLocal_simpleLeftSum
  apply Finset.measurable_fun_sum
  intro i hi
  exact (hm _).mul ((hm _).sub (hm _))

lemma continuousLocal_compactLeftLift_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T n : ℕ) :
    Measurable (continuousLocal_compactLeftLift P M hc T n) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have he : (fun ω => continuousLocal_compactLeftLift P M hc T n ω t)=
      (fun ω => if ω ∈ continuousLocal_continuityBadSet P M hc then 0 else
        continuousLocal_physicalLeftProcess M T n t ω) := by
    funext ω
    by_cases hω : ω ∈ continuousLocal_continuityBadSet P M hc <;>
      simp [continuousLocal_compactLeftLift,hω] <;> rfl
  rw [he]
  exact measurable_const.ite (continuousLocal_continuityBadSet_measurable P M hc)
    (continuousLocal_physicalLeftProcess_measurable M hm T n t)

end
end ProSto.Martingales
