import ProSto.Basics.StableLevyIndependentIncrementSequence
import ProSto.Basics.StableLevyOrderedFiniteLaws

/-! Actual infinite independent-increment model for every finite ordered
observation grid, with zero increments after the terminal grid point.
The finite prefix and cumulative laws are recovered from the model. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyFiniteGridDuration {k : ℕ} (u : Fin (k+1) → ℝ≥0) (j : ℕ) : ℝ≥0 :=
  if h : j < k then u (⟨j,h⟩ : Fin k).succ-u (⟨j,h⟩ : Fin k).castSucc else 0

theorem stableLevyFiniteGridDuration_fin {k : ℕ} (u : Fin (k+1) → ℝ≥0) (j : Fin k) :
    stableLevyFiniteGridDuration u j.val = u j.succ-u j.castSucc := by
  simp only [stableLevyFiniteGridDuration,dite_eq_left j.isLt]

theorem stableLevyIndependentIncrementSequenceLaw_prefix (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ → ℝ≥0) (k : ℕ) :
    HasLaw (fun z : ℕ → ℝ => fun j : Fin k => z j.val)
      (stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 (fun j : Fin k => d j.val))
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 d) := by
  have hi := (stableLevyIndependentIncrementSequenceLaw_independent α p hα hα2 hp0 hp1 d).precomp
    (g := fun j : Fin k => j.val) Fin.val_injective
  exact hi.hasLaw_pi (fun j => stableLevyIndependentIncrementSequenceLaw_eval α p hα hα2 hp0 hp1 d j.val)

theorem stableLevy_finite_grid_increment_model (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) :
    HasLaw (fun z : ℕ → ℝ => fun j : Fin k => z j.val)
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 u)
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration u)) := by
  have h := stableLevyIndependentIncrementSequenceLaw_prefix α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration u) k
  simpa only [stableLevyOrderedIncrementLaw,stableLevyFiniteGridDuration_fin] using h

theorem stableLevy_finite_grid_value_model (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) :
    HasLaw (fun z : ℕ → ℝ => stableLevyCumulativeVector (fun j : Fin k => z j.val))
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u)
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration u)) := by
  have h := stableLevy_finite_grid_increment_model α p hα hα2 hp0 hp1 u
  refine ⟨(stableLevyCumulativeVector_continuous k).measurable.comp_aemeasurable h.aemeasurable,?_⟩
  rw [stableLevyOrderedValueLaw,← h.map_eq,
    Measure.map_map (stableLevyCumulativeVector_continuous k).measurable (by fun_prop)]
  rfl

end ProSto.Basics
