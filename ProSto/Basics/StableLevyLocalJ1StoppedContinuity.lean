import ProSto.Basics.StableLevyLocalJ1WarpedFiniteSteps
import ProSto.Basics.StableLevyLocalJ1UniformAndStoppingBounds
import ProSto.Basics.StableLevyJ1Convergence
import Mathlib.Topology.Sequences

/-! Constant extension from each positive finite horizon is continuous
into the derived integral local J1 metric. Finite-step approximations and
actual aligning clocks prove this; restriction continuity is not assumed. -/
open Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1StoppedExtension_tendsto (H : ℝ≥0) (hH : 0 < H)
    (x : ℕ → StableLevyJ1Path) (y : StableLevyJ1Path) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => stableLevyLocalJ1StoppedExtension H hH (x n)) atTop
      (𝓝 (stableLevyLocalJ1StoppedExtension H hH y)) := by
  obtain ⟨σ,ht,hs⟩ := (stableLevyJ1Path_tendsto_iff x y).mp hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,h0,h1,hK⟩ := stableLevyCadlag_finite_step_uniform_approximation y.val y.cadlag (ε/8) (by positivity)
  let g := fun n => stableLevyLocalJ1WarpedFiniteStep K h0 y.val (σ n)
  let g0 := stableLevyLocalJ1WarpedFiniteStep K h0 y.val (OrderIso.refl _)
  have hg := stableLevyLocalJ1_stopped_warped_finite_step_tendsto H hH K h0 y.val σ ht
  have hg0 : dist (stableLevyLocalJ1StoppedExtension H hH g0)
      (stableLevyLocalJ1StoppedExtension H hH y) ≤ ε/8 := by
    apply stableLevyLocalJ1_dist_le_of_uniform _ _ _ (by positivity)
    intro t
    change dist (g0.val (stableLevyLocalJ1UnitClamp H t)) (y.val (stableLevyLocalJ1UnitClamp H t)) ≤ _
    rw [stableLevyLocalJ1WarpedFiniteStep_val]
    exact (hK _).le
  have hb : ∀ᶠ n in atTop,stableLevyJ1SpaceError (x n).val y.val (σ n) < ENNReal.ofReal (ε/8) :=
    (tendsto_order.mp hs).2 _ (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hb,(Metric.tendsto_nhds.mp hg) (ε/4) (by positivity)] with n hn hgn
  have hxn : dist (stableLevyLocalJ1StoppedExtension H hH (x n))
      (stableLevyLocalJ1StoppedExtension H hH (g n)) ≤ ε/4 := by
    apply stableLevyLocalJ1_dist_le_of_uniform _ _ _ (by positivity)
    intro t
    let u := stableLevyLocalJ1UnitClamp H t
    change dist ((x n).val u) ((g n).val u) ≤ _
    have he : edist ((x n).val u) (y.val ((σ n).symm u)) < ENNReal.ofReal (ε/8) := by
      have hh := (le_iSup (fun v => edist ((x n).val (σ n v)) (y.val v)) ((σ n).symm u)).trans_lt hn
      simpa only [OrderIso.apply_symm_apply] using hh
    have hd : dist ((x n).val u) (y.val ((σ n).symm u)) < ε/8 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by simpa only [edist_dist] using he)
    have hf : dist (y.val ((σ n).symm u)) ((g n).val u) < ε/8 := by
      rw [stableLevyLocalJ1WarpedFiniteStep_val,dist_comm]
      exact hK _
    exact (dist_triangle ((x n).val u) (y.val ((σ n).symm u)) ((g n).val u)).trans (by linarith)
  have hh := dist_triangle (stableLevyLocalJ1StoppedExtension H hH (x n))
    (stableLevyLocalJ1StoppedExtension H hH (g n)) (stableLevyLocalJ1StoppedExtension H hH y)
  have hh2 := dist_triangle (stableLevyLocalJ1StoppedExtension H hH (g n))
    (stableLevyLocalJ1StoppedExtension H hH g0) (stableLevyLocalJ1StoppedExtension H hH y)
  linarith

theorem stableLevyLocalJ1StoppedExtension_continuous (H : ℝ≥0) (hH : 0 < H) :
    Continuous (stableLevyLocalJ1StoppedExtension H hH) := by
  apply continuous_iff_seqContinuous.mpr
  intro x y hx
  exact stableLevyLocalJ1StoppedExtension_tendsto H hH x y hx

end ProSto.Basics
