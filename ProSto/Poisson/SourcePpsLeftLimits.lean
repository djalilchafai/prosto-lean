import ProSto.Poisson.SourcePpsCharacterizationClauses

/-!
# Left limits in `pps-carac` (`ch-poisson.tex` 828–831, repair)

The setting of theorem `pps-carac` asserts that almost surely nondecreasing,
right-continuous paths `t ↦ N_t` on `ℝ_+` have left limits ("donc avec
limites à gauche"): almost surely, at every `t > 0`, `N_s` converges as
`s → t⁻`. Right continuity is not needed for this; it is kept as the
theorem's hypothesis, and the path is càdlàg on `ℝ_+`.
-/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Poisson

/-- `ch-poisson.tex` 828–831, "(donc avec limites à gauche)": under the
hypotheses of `pps-carac`, almost surely the path has a left limit at every
`t > 0` (and is right-continuous at every `t ≥ 0`). -/
theorem source_pps_paths_left_limits
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ → ℕ)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t) :
    ∀ᵐ ω ∂P, (∀ t : ℝ, 0 < t → ∃ l : ℕ, Tendsto (N ω) (𝓝[<] t) (𝓝 l)) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t) := by
  filter_upwards [hmono, hcont] with ω hm hc
  refine ⟨fun t ht => ?_, hc⟩
  let g : ℝ → ℕ := fun s => N ω (max s 0)
  have hg : Monotone g := fun a b hab =>
    hm _ _ (le_max_right _ _) (max_le_max hab le_rfl)
  refine ⟨sSup (g '' Iio t), (hg.tendsto_nhdsLT t).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  simp only [g, max_eq_left hs.1.le]

end ProSto.Poisson
