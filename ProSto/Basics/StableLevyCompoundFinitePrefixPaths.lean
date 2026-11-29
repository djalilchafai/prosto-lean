import ProSto.Basics.StableLevyCompoundFinitePrefixParameters
import ProSto.Basics.StableLevyJ1ActualTrajectoryLaws
import ProSto.Poisson.SourcePoissonFinitePast

/-! Actual finite-prefix paths agree with the full compound trajectory
whenever its actual horizon count is at most the prefix length. The
identity includes arrival ties at the terminal observation time. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

def stableLevyCompoundFinitePrefixJ1Trajectory (k : ℕ) (T : ℝ≥0)
    (ω : StableLevyCompoundPathSample) : StableLevyJ1Path :=
  stableLevyJ1RealFiniteJumpPath (stableLevyCompoundFinitePrefixParameters k T ω).1
    (stableLevyCompoundFinitePrefixParameters k T ω).2

theorem stableLevyCompoundFinitePrefixJ1Trajectory_measurable (k : ℕ) (T : ℝ≥0) :
    Measurable (stableLevyCompoundFinitePrefixJ1Trajectory k T) :=
  (stableLevyJ1RealFiniteJumpPath_measurable k).comp
    (stableLevyCompoundFinitePrefixParameters_measurable k T)

theorem stableLevyCompound_arrival_le_iff_index_lt_count (ω : StableLevyCompoundPathSample)
    (t : ℝ≥0) (j : ℕ) :
    sourcePoissonArrival ω.1.val (j+1) ≤ (t : ℝ) ↔ j < sourcePoissonCount ω.1.val t := by
  let m := sourcePoissonCount ω.1.val t
  have hb := (sourcePoissonCount_eq_iff_bracket ω.1.val t t.property
    ω.1.property.1 ω.1.property.2 m).mp rfl
  have hs := sourcePoissonArrival_strictMono ω.1.val ω.1.property.1
  constructor
  · intro hj
    by_contra hh
    have hm : m+1 ≤ j+1 := Nat.succ_le_succ (le_of_not_gt hh)
    exact (not_lt.mpr ((hs.monotone hm).trans hj)) hb.2
  · intro hj
    exact (hs.monotone (Nat.succ_le_iff.mpr hj)).trans hb.1

theorem stableLevyCompoundFinitePrefixJ1Trajectory_eq (k : ℕ) (T : ℝ≥0) (hT : 0 < T)
    (ω : StableLevyCompoundPathSample) (hcount : sourcePoissonCount ω.1.val T ≤ k) :
    stableLevyCompoundFinitePrefixJ1Trajectory k T ω = stableLevyCompoundJ1Trajectory T ω := by
  apply StableLevyJ1Path.ext
  funext t
  rw [show (stableLevyCompoundFinitePrefixJ1Trajectory k T ω).val t = _ from
    stableLevyJ1RealFiniteJumpPath_apply _ _ t]
  let s := stableLevyJ1ScaledTime T t
  have hs : s ≤ T := mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ T from bot_le)
    (show (⟨t.val,t.property.1⟩ : ℝ≥0) ≤ 1 from t.property.2)
  have hm : sourcePoissonCount ω.1.val s ≤ k :=
    (sourcePoissonCount_mono ω.1.val s T s.property hs ω.1.property.1 ω.1.property.2).trans hcount
  have he (j : Fin k) : (stableLevyCompoundFinitePrefixParameters k T ω).1 j ≤ (t : ℝ) ↔
      j.val < sourcePoissonCount ω.1.val s := by
    change sourcePoissonArrival ω.1.val (j.val+1)/(T : ℝ) ≤ (t : ℝ) ↔ _
    rw [div_le_iff₀ (show (0 : ℝ) < T from hT)]
    have hc : (t : ℝ)*(T : ℝ) = (s : ℝ) := mul_comm _ _
    rw [hc]
    exact stableLevyCompound_arrival_le_iff_index_lt_count ω s j.val
  simp_rw [he]
  change (∑ j : Fin k,if j.val < sourcePoissonCount ω.1.val s then ω.2 j.val else 0) =
    ∑ j ∈ Finset.range (sourcePoissonCount ω.1.val s),ω.2 j
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < sourcePoissonCount ω.1.val s then ω.2 j else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.trans_le hm,h⟩⟩

end ProSto.Basics
