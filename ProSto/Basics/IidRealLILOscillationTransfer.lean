import ProSto.Basics.IidRealLILLimitPerturbation

/-! Two-sided oscillation transfer. The discrete sample gives one pair of
bounds; approximation of every late observation by a discrete sample gives
the opposite pair. A subsequence alone would not suffice. -/

open Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_oscillation_transfer {T : Type*} (f : Filter T) [NeBot f]
    (u : T → ℝ) (g : ℕ → ℝ) (τ : ℕ → T) (j : T → ℕ)
    (hτ : Tendsto τ atTop f) (hj : Tendsto j f atTop)
    (hi : liminf (fun t => (u t : EReal)) f = -1)
    (hs : limsup (fun t => (u t : EReal)) f = 1)
    (he₁ : Tendsto (fun n => g n - u (τ n)) atTop (𝓝 0))
    (he₂ : Tendsto (fun t => g (j t) - u t) f (𝓝 0)) :
    liminf (fun n => (g n : EReal)) atTop = -1 ∧
    limsup (fun n => (g n : EReal)) atTop = 1 := by
  have h₁ := iidRealLIL_same_limits_of_sub_tendsto_zero atTop
    (fun n => u (τ n)) g he₁
  have h₂ := iidRealLIL_same_limits_of_sub_tendsto_zero f u
    (fun t => g (j t)) he₂
  have hil : (-1 : EReal) ≤ liminf (fun n => (g n : EReal)) atTop := by
    rw [h₁.1, ← hi]
    exact hτ.liminf_le_liminf_comp (u := fun t => (u t : EReal))
  have hiu : liminf (fun n => (g n : EReal)) atTop ≤ -1 := by
    rw [← hi, ← h₂.1]
    exact hj.liminf_le_liminf_comp (u := fun n => (g n : EReal))
  have hsu : limsup (fun n => (g n : EReal)) atTop ≤ 1 := by
    rw [h₁.2, ← hs]
    exact hτ.limsup_comp_le_limsup (u := fun t => (u t : EReal))
  have hsl : (1 : EReal) ≤ limsup (fun n => (g n : EReal)) atTop := by
    rw [← hs, ← h₂.2]
    exact hj.limsup_comp_le_limsup (u := fun n => (g n : EReal))
  exact ⟨le_antisymm hiu hil, le_antisymm hsu hsl⟩

end ProSto.Basics
