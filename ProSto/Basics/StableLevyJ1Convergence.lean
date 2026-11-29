import ProSto.Basics.StableLevyJ1FiniteDistance
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Exact time-change characterization of convergence in the genuine J1
metric. Approximate minimizers of the proved infimal metric are selected;
no existence of a favorable time change is assumed as a target premise. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1Path_tendsto_iff (x : ℕ → StableLevyJ1Path) (y : StableLevyJ1Path) :
    Tendsto x atTop (𝓝 y) ↔
      ∃ σ : ℕ → StableLevyJ1TimeChange,
        Tendsto (fun n => stableLevyJ1TimeError (σ n)) atTop (𝓝 0) ∧
        Tendsto (fun n => stableLevyJ1SpaceError (x n).val y.val (σ n)) atTop (𝓝 0) := by
  constructor
  · intro h
    let δ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1/((n : ℝ)+1))
    have hδ (n : ℕ) : δ n ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hex (n : ℕ) : ∃ σ : StableLevyJ1TimeChange,
        stableLevyJ1Cost (x n).val y.val σ < edist (x n) y+δ n :=
      (stableLevyJ1EDist_lt_iff _ _ _).mp
        (ENNReal.lt_add_right (edist_ne_top (x n) y) (hδ n))
    choose σ hσ using hex
    have hd : Tendsto (fun n => edist (x n) y) atTop (𝓝 0) := by
      simpa only [edist_self] using h.edist (tendsto_const_nhds (x := y))
    have hδ0 : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ,Function.comp_def,ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc : Tendsto (fun n => stableLevyJ1Cost (x n).val y.val (σ n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_add] using hd.add hδ0) (fun _ => bot_le) (fun n => (hσ n).le)
    refine ⟨σ,?_,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ => bot_le) (fun _ => le_max_left _ _)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ => bot_le) (fun _ => le_max_right _ _)
  · rintro ⟨σ,ht,hs⟩
    have hc : Tendsto (fun n => stableLevyJ1Cost (x n).val y.val (σ n)) atTop (𝓝 0) := by
      simpa only [stableLevyJ1Cost,max_self] using ht.max hs
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hc).2 ε hε] with n hn
    exact (stableLevyJ1EDist_le_cost (x n).val y.val (σ n)).trans_lt hn

end ProSto.Basics
