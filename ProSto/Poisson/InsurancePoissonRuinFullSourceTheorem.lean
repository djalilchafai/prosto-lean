import ProSto.Poisson.InsurancePoissonRuinPathwise
import ProSto.Poisson.SourcePoissonClockNonexplosion

/-!
# Insurance ruin at the actual Poisson arrival clock

Source: examen-prosto-2025-2026.tex:130–132, fourth Ruine subquestion.
All processes are built on the original sample space from its actual iid
exponential waits and its actual claims. No independence or moment assumption
on the claims is needed for this deterministic event equivalence; hence the
original iid independent-claim model is included without a stronger premise.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem measurable_insuranceRuinWalk
    {Ω : Type*} [MeasurableSpace Ω] (E X : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i)) (p : ℝ) (n : ℕ) :
    Measurable (fun ω => insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) p n) := by
  unfold insuranceRuinWalk
  exact Finset.measurable_sum _ (fun i _ => (hX i).sub (measurable_const.mul (hE i)))

theorem measurableSet_insuranceRuinWalkSup_gt
    {Ω : Type*} [MeasurableSpace Ω] (E X : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i)) (c p : ℝ) :
    MeasurableSet {ω | (c : EReal) <
      insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) p} := by
  simp only [insuranceRuinWalkSup_gt_iff]
  simpa only [Set.iUnion_ofPred] using MeasurableSet.iUnion (fun n =>
    measurableSet_lt (measurable_const : Measurable (fun _ : Ω => c))
      (measurable_insuranceRuinWalk E X hE hX p n))

/-- Complete original fourth subquestion: actual extended ruin time is finite
exactly when the actual embedded random walk exceeds c, up to a null set;
therefore their original-space probabilities are equal. -/
theorem insurancePoissonRuin_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (c p : ℝ) (_hc : 0 ≤ c) (hp : 0 < p) :
    (∀ᵐ ω ∂P,
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) c p < ⊤ ↔
        (c : EReal) < insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) p) ∧
    NullMeasurableSet {ω |
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) c p < ⊤} P ∧
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) c p < ⊤} =
      P {ω | (c : EReal) < insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) p} := by
  have hae : ∀ᵐ ω ∂P,
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) c p < ⊤ ↔
        (c : EReal) < insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) p := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
    exact insuranceRuin_pathwise_event _ _ c p hp.le hω.1 hω.2
  have he : {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) c p < ⊤} =ᵐ[P]
      {ω | (c : EReal) < insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) p} := by
    filter_upwards [hae] with ω hω
    exact propext hω
  have hm := measurableSet_insuranceRuinWalkSup_gt E X hE hX c p
  exact ⟨hae, hm.nullMeasurableSet.congr he.symm, measure_congr he⟩

end ProSto.Poisson
