import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Directed pointwise suprema of measures, used to construct the all-Borel
inner-regular Haar measure without countability assumptions on the group. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

theorem innerHaar_finset_sum_iSup {ι κ : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (s : Finset κ) (f : κ → ι → ℝ≥0∞)
    (hf : ∀ k, Monotone (f k)) :
    (∑ k ∈ s, ⨆ i, f k i) = ⨆ i, ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [ih]
    exact ENNReal.iSup_add_iSup_of_monotone (hf k)
      (fun i j hij => Finset.sum_le_sum fun a _ => hf a hij)

theorem innerHaar_tsum_iSup {ι κ : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (f : κ → ι → ℝ≥0∞)
    (hf : ∀ k, Monotone (f k)) :
    (∑' k, ⨆ i, f k i) = ⨆ i, ∑' k, f k i := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    rw [innerHaar_finset_sum_iSup s f hf]
    exact iSup_le fun i => le_iSup_of_le i (ENNReal.sum_le_tsum s)
  · exact iSup_le fun i => ENNReal.tsum_le_tsum fun k => le_iSup (f k) i

def innerHaarDirectedMeasure {α ι : Type*} [MeasurableSpace α]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (μ : ι → Measure α) (hμ : Monotone μ) : Measure α :=
  Measure.ofMeasurable (fun A _ => ⨆ i, μ i A) (by simp) (by
    intro f hf hd
    simp_rw [measure_iUnion hd hf]
    exact (innerHaar_tsum_iSup (fun n i => μ i (f n))
      (fun n i j hij => hμ hij (f n))).symm)

theorem innerHaarDirectedMeasure_apply {α ι : Type*} [MeasurableSpace α]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (μ : ι → Measure α) (hμ : Monotone μ) (A : Set α) (hA : MeasurableSet A) :
    innerHaarDirectedMeasure μ hμ A = ⨆ i, μ i A := by
  exact Measure.ofMeasurable_apply A hA

end ProSto.Basics
