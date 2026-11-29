import ProSto.Basics.StableLevyJ1Convergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A genuine J1 limit of continuous paths is continuous. Thus the
source polygonal prelimit and step prelimit must remain distinguished
when the proposed limiting Lévy process has jumps. This deterministic
boundary does not assert that any specific stable model is discontinuous. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1_limit_of_continuous (x : ℕ → StableLevyJ1Path) (y : StableLevyJ1Path)
    (hx : ∀ n, Continuous (x n).val) (h : Tendsto x atTop (𝓝 y)) : Continuous y.val := by
  obtain ⟨σ,_,hs⟩ := (stableLevyJ1Path_tendsto_iff x y).mp h
  have hu : TendstoUniformly (fun n t => (x n).val (σ n t)) y.val atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hs).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)] with n hn
    intro t
    rw [dist_comm]
    exact edist_lt_ofReal.mp ((le_iSup (fun t => edist ((x n).val (σ n t)) (y.val t)) t).trans_lt hn)
  apply hu.continuous
  exact (Eventually.of_forall (fun n => (hx n).comp (σ n).continuous)).frequently

end ProSto.Basics
