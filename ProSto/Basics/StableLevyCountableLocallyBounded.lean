import ProSto.Basics.StableLevyCountableCompactMaximumTails

/-! Actual almost-sure local boundedness of the constructed countable
stable process, derived from moment-free uniform maximum tails. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_compact_bounded_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (T : ℝ≥0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∃ B : ℝ, ∀ i, u i ≤ T → |z i| ≤ B := by
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let bad : Set (ℕ → ℝ) := {z | ¬∃ B : ℝ, ∀ i, u i ≤ T → |z i| ≤ B}
  have hreal : P.real bad = 0 := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨B,hB,hbound⟩ := stableLevy_countable_compact_maximum_tails α p hα hα2 hp0 hp1 T ε hε
      have hsub : bad ⊆ {z : ℕ → ℝ | ∃ i, u i ≤ T ∧ B < |z i|} := by
        intro z hz
        by_contra hn
        apply hz
        refine ⟨B,fun i hi => ?_⟩
        exact not_lt.mp (fun hzi => hn ⟨i,hi,hzi⟩)
      simpa only [zero_add] using (measureReal_mono hsub).trans (hbound u)
    · exact measureReal_nonneg
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top P bad)).mp hreal

theorem stableLevy_countable_locally_bounded_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ T : ℕ, ∃ B : ℝ, ∀ i, u i ≤ (T : ℝ≥0) → |z i| ≤ B := by
  exact ae_all_iff.mpr (fun T => stableLevy_countable_compact_bounded_ae α p hα hα2 hp0 hp1 u (T : ℝ≥0))

end ProSto.Basics
