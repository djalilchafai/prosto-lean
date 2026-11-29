import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The original extended-indicator proof of Cantelli in ch-rappels.tex
lines 485–493. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics

/-- A measurable extended nonnegative variable with finite expectation is
finite almost surely. No integrable real-valued version is assumed. -/
theorem source_cantelli_finite_expectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0∞) (hm : Measurable X) (hf : (∫⁻ ω, X ω ∂P)<⊤) :
    ∀ᵐ ω ∂P, X ω<⊤ := ae_lt_top hm hf.ne

theorem source_cantelli_indicator_tonelli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (A i)) :
    let I := fun i => (A i).indicator (fun _ => (1:ℝ≥0∞))
    (∑' i, P (A i)) = ∑' i, ∫⁻ ω, I i ω ∂P ∧
      (∑' i, ∫⁻ ω, I i ω ∂P) = ∫⁻ ω, ∑' i, I i ω ∂P := by
  intro I
  refine ⟨tsum_congr fun i => ?_,?_⟩
  · simp [I,lintegral_indicator_const (hm i)]
  · exact (lintegral_tsum (fun i => (measurable_const.indicator (hm i)).aemeasurable)).symm

/-- Pointwise identity with the original limsup, valid even without
measurability of the events. -/
theorem source_cantelli_infinite_sum_event {Ω : Type*} (A : ℕ → Set Ω) :
    {ω | (∑' i, (A i).indicator (fun _ => (1:ℝ≥0∞)) ω)=⊤} = limsup A atTop := by
  classical
  ext ω
  let S : Set ℕ := {i | ω∈A i}
  have he : (∑' i, (A i).indicator (fun _ => (1:ℝ≥0∞)) ω) = S.encard := by
    rw [← ENNReal.tsum_set_one S,tsum_subtype S (fun _ => (1:ℝ≥0∞))]
    simp only [Set.indicator,S,Set.mem_ofPred_eq]
  rw [mem_ofPred_eq,he,mem_limsup_iff_frequently_mem,← Nat.cofinite_eq_atTop,frequently_cofinite_iff_infinite]
  simp [S]

/-- Apply the finite-expectation result to the actual indicator sum to obtain
the zero mass of the limsup without an independence assumption. -/
theorem source_cantelli_indicator_argument {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (A i)) (hf : (∑' i, P (A i))<⊤) :
    P (limsup A atTop)=0 := by
  let I := fun i => (A i).indicator (fun _ => (1:ℝ≥0∞))
  have h := source_cantelli_indicator_tonelli P A hm
  have finite := source_cantelli_finite_expectation P (fun ω => ∑' i, I i ω)
    (Measurable.tsum (fun i => measurable_const.indicator (hm i))) (by rwa [← h.2,← h.1])
  rw [← source_cantelli_infinite_sum_event A]
  simpa only [I,not_not] using ae_iff.mp (finite.mono fun ω hω => (ne_of_lt hω))

end ProSto.Basics
