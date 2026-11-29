import ProSto.Martingales.DoobStoppingSourceVariation

/-!
# Almost-sure bounded stopping in the source theorem

Source: `ch-martingales.tex:doobstopping`, (ii)(a). The stopping bound is only
almost sure. Finite-coordinate domination provides the terminal limit and
integrability with the original stopping time, without completion assumptions.
-/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales

theorem source_stopping_bounded_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) μ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (N : ℕ) (hb : ∀ᵐ ω ∂μ, T ω ≤ (N : WithTop ℕ)) :
    Integrable (stoppedValue X T) μ ∧
    Tendsto (fun n => ∫ ω, stoppedProcess X T n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue X T ω ∂μ)) := by
  let D : Ω → ℝ := fun ω => ∑ k ∈ Finset.range (N + 1), ‖X k ω‖
  have hD : Integrable D μ := by
    convert integrable_finsetSum' (Finset.range (N + 1)) (fun k _ => (hi k).norm) using 1
    funext ω
    simp [D]
  have hf : ∀ᵐ ω ∂μ, T ω ≠ ⊤ := by
    filter_upwards [hb] with ω hω
    exact ne_top_of_le_ne_top (by simp) hω
  have hm (n : ℕ) : AEStronglyMeasurable (stoppedProcess X T n) μ :=
    (integrable_stoppedProcess hT hi n).aestronglyMeasurable
  apply source_stopping_dominated_limit μ X T hf hm D hD
  intro n
  filter_upwards [hb] with ω hω
  cases ht : T ω with
  | top => simp only [ht, top_le_iff, Nat.cast_withTop, WithTop.coe_ne_top] at hω
  | coe t =>
    have htN : t ≤ N := by
      have h := hω
      rw [ht] at h
      simpa only [Nat.cast_withTop, WithTop.coe_le_coe] using h
    rw [sourceStoppedProcess_of_finite_value X T n ω t (by simpa only [Nat.cast_withTop] using ht)]
    change ‖X (min n t) ω‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖X k ω‖
    exact Finset.single_le_sum (fun k _ => norm_nonneg (X k ω))
      (Finset.mem_range.mpr (by omega))

end ProSto.Martingales
