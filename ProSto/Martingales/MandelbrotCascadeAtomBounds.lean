import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Max

/-! Finite high-atom sets and maximal atoms for finite real measures.
These are prerequisites for the archived all-threshold cascade assertion. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem cascadeAtomBounds_singleton_sum (μ : Measure ℝ) :
    (∑' x : ℝ, μ {x}) ≤ μ univ := by
  apply tsum_measure_le_measure_univ (fun x => (measurableSet_singleton x).nullMeasurableSet)
  intro x y hxy
  exact (disjoint_singleton.mpr hxy).aedisjoint

theorem cascadeAtomBounds_finite_high_atoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    (p : ℝ≥0∞) (hp : p ≠ 0) : {x : ℝ | p ≤ μ {x}}.Finite := by
  apply ENNReal.finite_const_le_of_tsum_ne_top _ hp
  exact ne_top_of_le_ne_top (measure_ne_top μ univ) (cascadeAtomBounds_singleton_sum μ)

theorem cascadeAtomBounds_exists_maximal_atom (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ha : ∃ a : ℝ, μ {a} ≠ 0) :
    ∃ a : ℝ, μ {a} ≠ 0 ∧ ∀ x : ℝ, μ {x} ≤ μ {a} := by
  classical
  obtain ⟨a,ha⟩ := ha
  let S := {x : ℝ | μ {a} ≤ μ {x}}
  have hS : S.Finite := cascadeAtomBounds_finite_high_atoms μ _ ha
  have haS : a ∈ hS.toFinset := by simp [S]
  obtain ⟨b,hb,hmax⟩ := hS.toFinset.exists_max_image (fun x : ℝ => μ {x}) ⟨a,haS⟩
  have hab : μ {a} ≤ μ {b} := hmax a haS
  refine ⟨b,ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ha) hab),?_⟩
  intro x
  by_cases hx : μ {a} ≤ μ {x}
  · exact hmax x (by simpa [S] using hx)
  · exact (le_of_not_ge hx).trans hab

end ProSto.Martingales
