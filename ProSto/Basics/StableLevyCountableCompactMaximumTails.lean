import ProSto.Basics.StableLevyCountableFiniteMaximumTails
import ProSto.Basics.StableLevyCountableCompactGrids

/-! Moment-free maximum tail bounds on the entire countable set of times
inside a compact interval, derived by increasing finite grids. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_compact_maximum_tails (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℕ → ℝ≥0,
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)).real
        {z : ℕ → ℝ | ∃ i, u i ≤ T ∧ B < |z i|} ≤ ε := by
  obtain ⟨B,hB,hfinite⟩ := stableLevy_countable_finite_maximum_tails α p hα hα2 hp0 hp1 T ε hε
  refine ⟨B,hB,fun u => ?_⟩
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let G := fun n => {z : ℕ → ℝ | ∃ i : stableLevyCountableCompactGrid u T n, B < |z i.val|}
  have hG : Monotone G := by
    intro n m hnm z hz
    rcases hz with ⟨i,hi⟩
    exact ⟨⟨i.val,stableLevyCountableCompactGrid_mono u T hnm i.property⟩,hi⟩
  have hUnion : (⋃ n, G n) = {z : ℕ → ℝ | ∃ i, u i ≤ T ∧ B < |z i|} := by
    ext z
    constructor
    · intro hz
      rcases mem_iUnion.mp hz with ⟨n,i,hi⟩
      exact ⟨i.val,(Finset.mem_filter.mp i.property).2,hi⟩
    · rintro ⟨i,hi,hzi⟩
      exact mem_iUnion.mpr ⟨i+1,⟨⟨i,stableLevyCountableCompactGrid_contains u T i (i+1) hi (Nat.lt_succ_self i)⟩,hzi⟩⟩
  have hmeasure : P {z : ℕ → ℝ | ∃ i, u i ≤ T ∧ B < |z i|} ≤ ENNReal.ofReal ε := by
    rw [← hUnion,hG.measure_iUnion]
    apply iSup_le
    intro n
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    have hh := hfinite u (stableLevyCountableCompactGrid u T n)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    simpa only [measureReal_def,ENNReal.toReal_ofReal hε.le] using hh
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  simpa only [measureReal_def,ENNReal.toReal_ofReal hε.le] using hh

end ProSto.Basics
