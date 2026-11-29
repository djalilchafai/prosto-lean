import ProSto.Gaussian.DarmoisSkitovichIteratedDifference

/-! Localization of iterated finite differences: all corner evaluations stay
in the actual neighborhood of vanishing when their increments approach zero.
This does not assume differentiability of a characteristic function. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovichIteratedDifference_eventually_zero
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (f : A → ℝ) (hf : ∀ᶠ x in 𝓝 (0 : A), f x = 0) (n : ℕ) :
    ∀ᶠ z : A × (Fin n → A) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f z.1 = 0 := by
  induction n with
  | zero =>
      have hp : Tendsto (Prod.fst : A × (Fin 0 → A) → A) (𝓝 (0,0)) (𝓝 0) :=
        continuous_fst.tendsto (0,0)
      simpa using hp.eventually hf
  | succ n ih =>
      let L : A × (Fin (n+1) → A) → A × (Fin n → A) :=
        fun z => (z.1 + z.2 0, fun i => z.2 i.succ)
      let R : A × (Fin (n+1) → A) → A × (Fin n → A) :=
        fun z => (z.1, fun i => z.2 i.succ)
      have hL : Tendsto L (𝓝 (0,0)) (𝓝 (0,0)) := by
        have hc : Continuous L := by dsimp [L]; fun_prop
        have he : L (0,0) = (0,0) := by ext <;> simp [L]
        simpa only [he] using hc.tendsto (0,0)
      have hR : Tendsto R (𝓝 (0,0)) (𝓝 (0,0)) := by
        have hc : Continuous R := by dsimp [R]; fun_prop
        have he : R (0,0) = (0,0) := by ext <;> simp [R]
        simpa only [he] using hc.tendsto (0,0)
      filter_upwards [hL.eventually ih, hR.eventually ih] with z h₁ h₂
      rw [List.ofFn_succ, darmoisSkitovichIteratedDifference_cons]
      change darmoisSkitovichIteratedDifference (List.ofFn (fun i => z.2 i.succ)) f
        (z.1 + z.2 0) -
        darmoisSkitovichIteratedDifference (List.ofFn (fun i => z.2 i.succ)) f z.1 = 0
      exact sub_eq_zero.mpr (h₁.trans h₂.symm)

end ProSto.Gaussian
