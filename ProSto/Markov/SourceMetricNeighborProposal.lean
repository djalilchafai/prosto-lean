import Mathlib.Probability.Distributions.Uniform
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import ProSto.Basics.UniformPMF

/-! The unit-distance proposal on a metric space with finite closed unit balls. -/
noncomputable section
open scoped ENNReal
namespace ProSto.Markov


theorem metropolis_metric_neighbor_proposal {E : Type*} [MetricSpace E]
    (balls : ∀ x : E, (Metric.closedBall x 1).Finite)
    (neighbors : ∀ x : E, (Metric.sphere x 1).Nonempty) :
    ∃ R : E → PMF E, ∀ x,
      (∑' y, ((R x) y).toReal) = 1 ∧
      (∀ y, ((R x) y).toReal = if dist x y = 1 then ((Metric.sphere x 1).ncard : ℝ)⁻¹ else 0) ∧
      ∀ y, 0 < (R x) y ↔ 0 < (R y) x := by
  classical
  have finite x := (balls x).subset Metric.sphere_subset_closedBall
  let N (x : E) := (finite x).toFinset
  have ne x : (N x).Nonempty := by
    obtain ⟨y,hy⟩ := neighbors x
    exact ⟨y,(finite x).mem_toFinset.mpr hy⟩
  let R (x : E) := uniformPMF (N x) (ne x)
  have support (x y : E) : 0 < R x y ↔ dist x y = 1 := by
    rw [pos_iff_ne_zero, ← PMF.mem_support_iff, uniformPMF_support, Finset.mem_coe]
    exact (finite x).mem_toFinset.trans Metric.mem_sphere'
  refine ⟨R,fun x => ⟨?_,?_,fun y => (support x y).trans ((dist_comm x y) ▸ (support y x).symm)⟩⟩
  · rw [← ENNReal.tsum_toReal_eq (fun y => (R x).apply_ne_top y), (R x).tsum_coe, ENNReal.toReal_one]
  · intro y
    have mem : y ∈ N x ↔ dist x y = 1 := (finite x).mem_toFinset.trans Metric.mem_sphere'
    have card : (N x).card = (Metric.sphere x 1).ncard := (Set.ncard_eq_toFinset_card _ (finite x)).symm
    by_cases h : dist x y = 1
    · simp [R,uniformPMF_apply,mem.mpr h,h,card]
    · have hn : y ∉ N x := fun z => h (mem.mp z)
      simp [R,uniformPMF_apply,hn,h]
end ProSto.Markov
