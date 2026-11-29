import ProSto.Basics.StableLevyJ1Convergence

/-! Uniform convergence of actual cadlag paths implies convergence in
the genuine J1 metric, using the identity clock as an explicit witness. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1Path_tendsto_of_uniform (x : ℕ → StableLevyJ1Path) (y : StableLevyJ1Path)
    (hu : TendstoUniformly (fun n => (x n).val) y.val atTop) : Tendsto x atTop (𝓝 y) := by
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  filter_upwards [(EMetric.tendstoUniformly_iff.mp hu) δ hδ] with n hn
  have hs : stableLevyJ1SpaceError (x n).val y.val (OrderIso.refl _) ≤ δ := by
    apply iSup_le
    intro t
    simpa only [OrderIso.refl_apply,edist_comm] using (hn t).le
  have ht : stableLevyJ1TimeError (OrderIso.refl StableLevyJ1Time) = 0 := by
    simp only [stableLevyJ1TimeError,OrderIso.refl_apply,edist_self,iSup_const]
  have hc : stableLevyJ1Cost (x n).val y.val (OrderIso.refl _) ≤ δ := by
    exact max_le (ht ▸ bot_le) hs
  exact (stableLevyJ1EDist_le_cost (x n).val y.val (OrderIso.refl _)).trans hc |>.trans_lt hδε

end ProSto.Basics
