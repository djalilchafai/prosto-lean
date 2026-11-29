import ProSto.Basics.StableLevyJ1SupportedKnotTimeChange

/-! Uniform time-error calculus for actual order-isomorphic clocks. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1TimeError_refl : stableLevyJ1TimeError (OrderIso.refl StableLevyJ1Time) = 0 := by
  simp [stableLevyJ1TimeError]

theorem stableLevyJ1TimeError_eval (σ : StableLevyJ1TimeChange) (t : StableLevyJ1Time) :
    edist (σ t) t ≤ stableLevyJ1TimeError σ := le_iSup (fun t => edist (σ t) t) t

theorem stableLevyJ1TimeError_comp (σ τ : StableLevyJ1TimeChange) :
    stableLevyJ1TimeError (σ.trans τ) ≤ stableLevyJ1TimeError τ+stableLevyJ1TimeError σ := by
  apply iSup_le
  intro t
  exact (edist_triangle (τ (σ t)) (σ t) t).trans
    (add_le_add (stableLevyJ1TimeError_eval τ (σ t)) (stableLevyJ1TimeError_eval σ t))

theorem stableLevyJ1TimeError_supported_bound (a r s : StableLevyJ1Time)
    (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1) :
    stableLevyJ1TimeError (stableLevyJ1SupportedKnotTimeChange a r s a.property.1 har has hr1 hs1) ≤ edist s r := by
  simpa only [edist_dist,Subtype.dist_eq,Real.dist_eq] using
    stableLevyJ1SupportedKnotTimeChange_time_error a r s a.property.1 har has hr1 hs1

theorem stableLevyJ1TimeError_value_bound (σ : StableLevyJ1TimeChange) (s t : StableLevyJ1Time) :
    edist s (σ t) ≤ edist s t+stableLevyJ1TimeError σ := by
  apply (edist_triangle s t (σ t)).trans
  apply add_le_add le_rfl
  simpa only [edist_comm] using stableLevyJ1TimeError_eval σ t

theorem stableLevyJ1TimeError_eval_tendsto (σ : ℕ → StableLevyJ1TimeChange)
    (hσ : Tendsto (fun n => stableLevyJ1TimeError (σ n)) atTop (𝓝 0))
    (t : ℕ → StableLevyJ1Time) (t₀ : StableLevyJ1Time) (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => σ n (t n)) atTop (𝓝 t₀) := by
  have hd : Tendsto (fun n => edist (t n) t₀) atTop (𝓝 0) := by
    simpa only [edist_self] using ht.edist (tendsto_const_nhds (x := t₀))
  have hu : Tendsto (fun n => stableLevyJ1TimeError (σ n)+edist (t n) t₀) atTop (𝓝 0) := by
    simpa only [zero_add] using hσ.add hd
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hu).2 ε hε] with n hn
  exact ((edist_triangle (σ n (t n)) (t n) t₀).trans
    (add_le_add (stableLevyJ1TimeError_eval (σ n) (t n)) le_rfl)).trans_lt hn

end ProSto.Basics
