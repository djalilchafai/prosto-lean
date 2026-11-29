import ProSto.Basics.StableLevyJ1Convergence

/-! Addition of a real constant is continuous for genuine J1 convergence.
The argument uses the actual selected clocks and a derived space bound. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1AddConstant (c : ℝ) (x : StableLevyJ1Path) : StableLevyJ1Path :=
  ⟨fun t => c+x.val t,(IsCadlag.const : IsCadlag (fun _ : StableLevyJ1Time => c)).continuous_comp₂ x.cadlag continuous_add⟩

theorem stableLevyJ1AddConstant_space_error (c d : ℝ) (x y : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) :
    stableLevyJ1SpaceError (stableLevyJ1AddConstant c x).val (stableLevyJ1AddConstant d y).val σ ≤
      edist c d+stableLevyJ1SpaceError x.val y.val σ := by
  apply iSup_le
  intro t
  change edist (c+x.val (σ t)) (d+y.val t) ≤ _
  have hb : edist (c+x.val (σ t)) (d+y.val t) ≤ edist c d+edist (x.val (σ t)) (y.val t) := by
    simp only [edist_eq_enorm_sub]
    rw [show c+x.val (σ t)-(d+y.val t) = (c-d)+(x.val (σ t)-y.val t) by ring]
    exact enorm_add_le _ _
  exact hb.trans (add_le_add le_rfl (le_iSup (fun t => edist (x.val (σ t)) (y.val t)) t))

theorem stableLevyJ1AddConstant_tendsto (c : ℕ → ℝ) (d : ℝ) (x : ℕ → StableLevyJ1Path) (y : StableLevyJ1Path)
    (hc : Tendsto c atTop (𝓝 d)) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => stableLevyJ1AddConstant (c n) (x n)) atTop (𝓝 (stableLevyJ1AddConstant d y)) := by
  obtain ⟨σ,ht,hs⟩ := (stableLevyJ1Path_tendsto_iff x y).mp hx
  apply (stableLevyJ1Path_tendsto_iff _ _).mpr
  refine ⟨σ,ht,?_⟩
  have hce : Tendsto (fun n => edist (c n) d) atTop (𝓝 0) := by
    simpa only [edist_self] using hc.edist (tendsto_const_nhds (x := d))
  have hb : Tendsto (fun n => edist (c n) d+stableLevyJ1SpaceError (x n).val y.val (σ n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hce.add hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    (fun n => stableLevyJ1AddConstant_space_error (c n) d (x n) y (σ n))

end ProSto.Basics
