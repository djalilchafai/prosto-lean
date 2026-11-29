import ProSto.Poisson.InsuranceFortuneZeroClaimModel
import ProSto.Poisson.InsuranceFortuneJumpContainment

/-! Explicit resolution of the unqualified equal-jump-times phrase in
exam2025:426–428. A genuine original iid model has count jumps at which the
actual fortune is continuous, with positive probability. The corrected
containment and arrival detection statements preserve the valid ruin route. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

namespace InsuranceFortuneZeroClaimCounterexample
open InsuranceFortuneSignedCounterexample InsuranceFortuneZeroClaimModel
open InsuranceNestedTimeCountermodel

def missingFirstFortuneJump (ω : Ω) : Prop :=
  ¬ ContinuousAt (sourcePoissonPath (fun i => E i ω)) (firstArrival ω) ∧
    ContinuousAt (insuranceRuinFortune (fun i => E i ω) (fun i => C i ω) 0 1) (firstArrival ω)

theorem missingFirstFortuneJump_iff_zero_claim :
    ∀ᵐ ω ∂P, missingFirstFortuneJump ω ↔ C 0 ω=0 := by
  filter_upwards [sourcePoisson_clock_good_ae P E 1 (by norm_num) eLaw original_model.wait_independent,
    firstArrival_is_actual_arrival] with ω hw ht
  let T : ℝ≥0 := ⟨sourcePoissonArrival (fun i => E i ω) (0+1),
    Finset.sum_nonneg (fun i _ => (hw.1 i).le)⟩
  have he : firstArrival ω=T := Subtype.ext ht
  unfold missingFirstFortuneJump
  rw [he]
  exact and_iff_right (insuranceCount_discontinuous_at_arrival _ hw.1 hw.2 0) |>.trans
    (insuranceFortune_continuousAt_arrival_iff _ _ 0 1 hw.1 hw.2 0)

theorem missingFirstFortuneJump_nullMeasurable : NullMeasurableSet {ω | missingFirstFortuneJump ω} P := by
  have hm : MeasurableSet {ω | C 0 ω=0} := measurableSet_eq_fun (C_measurable 0) measurable_const
  apply hm.nullMeasurableSet.congr
  filter_upwards [missingFirstFortuneJump_iff_zero_claim] with ω hw
  exact propext hw.symm

theorem missingFirstFortuneJump_probability :
    P {ω | missingFirstFortuneJump ω}=ENNReal.ofReal (1-q) := by
  rw [← zero_claim_atom_probability]
  apply measure_congr
  filter_upwards [missingFirstFortuneJump_iff_zero_claim] with ω hw
  exact propext hw

theorem missingFirstFortuneJump_positive_probability : 0<P {ω | missingFirstFortuneJump ω} := by
  rw [missingFirstFortuneJump_probability]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr q_bounds.2)

/-- False literal claim: the actual discontinuity sets need not coincide. -/
theorem literal_equal_jump_times_false :
    ¬ (∀ᵐ ω ∂P,
      {t : ℝ≥0 | ¬ ContinuousAt (insuranceRuinFortune (fun i => E i ω) (fun i => C i ω) 0 1) t} =
      {t : ℝ≥0 | ¬ ContinuousAt (sourcePoissonPath (fun i => E i ω)) t}) := by
  intro hh
  have he : ∀ᵐ ω ∂P, ¬ missingFirstFortuneJump ω := by
    filter_upwards [hh] with ω hw hf
    have hc : firstArrival ω ∈ {t : ℝ≥0 | ¬ ContinuousAt
        (sourcePoissonPath (fun i => E i ω)) t} := hf.1
    rw [← hw] at hc
    exact hc hf.2
  have hz : P {ω | missingFirstFortuneJump ω}=0 := by
    simpa only [ae_iff,not_not] using he
  exact missingFirstFortuneJump_positive_probability.ne' hz

end InsuranceFortuneZeroClaimCounterexample

/-- Labelled corrected source companion under exactly the primitive model. -/
theorem InsurancePoissonRuinDriftModel.jump_containment_corrected_companion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, ¬ ContinuousAt
        (insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium) t →
        ∃ n : ℕ,(t:ℝ)=sourcePoissonArrival (fun i => E i ω) (n+1) ∧ X n ω≠0) ∧
      (∀ n : ℕ,∃ T : ℝ≥0,(T:ℝ)=sourcePoissonArrival (fun i => E i ω) (n+1) ∧
        ¬ ContinuousAt (sourcePoissonPath (fun i => E i ω)) T ∧
        (ContinuousAt (insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium) T ↔ X n ω=0)) ∧
      (∀ t : ℝ≥0,insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium t<0 →
        ∃ (n : ℕ) (T : ℝ≥0),(T:ℝ)=sourcePoissonArrival (fun i => E i ω) (n+1) ∧ T≤t ∧
          insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium T<0)) ∧
    (∀ᵐ ω ∂P,
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤ ↔
        (capital:EReal)< insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) premium) ∧
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} =
      P {ω | (capital:EReal)< insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) premium} := by
  have hr := insurancePoissonRuin_full_source_theorem P E X h.wait_measurable h.claim_measurable
    rate h.rate_pos h.wait_law h.wait_independent capital premium h.capital_nonneg h.premium_pos
  refine ⟨?_,hr.1,hr.2.2⟩
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent]
    with ω hw
  refine ⟨?_,?_,?_⟩
  · exact insuranceFortune_discontinuities_contained_in_nonzero_arrivals _ _ capital premium hw.1 hw.2
  · intro n
    refine ⟨⟨sourcePoissonArrival (fun i => E i ω) (n+1),
      Finset.sum_nonneg (fun i _ => (hw.1 i).le)⟩,rfl,?_,?_⟩
    · exact insuranceCount_discontinuous_at_arrival _ hw.1 hw.2 n
    · exact insuranceFortune_continuousAt_arrival_iff _ _ capital premium hw.1 hw.2 n
  · exact insuranceFortune_negative_detected_at_arrival _ _ capital premium h.capital_nonneg
      h.premium_pos.le hw.1 hw.2

/-- The source countermodel has the original primitive hypotheses and an
actual positive-probability missing fortune jump. The labelled generic
companion above retains the valid containment and ruin conclusions. -/
theorem insuranceFortune_zero_claim_source_resolution :
    InsurancePoissonRuinDriftModel InsuranceFortuneSignedCounterexample.P
      InsuranceFortuneSignedCounterexample.E InsuranceFortuneZeroClaimModel.C
      1 InsuranceFortuneZeroClaimModel.q InsuranceFortuneZeroClaimModel.q 0 1 ∧
    0<InsuranceFortuneSignedCounterexample.P
      {ω | InsuranceFortuneZeroClaimCounterexample.missingFirstFortuneJump ω} :=
  ⟨InsuranceFortuneZeroClaimModel.original_model,
    InsuranceFortuneZeroClaimCounterexample.missingFirstFortuneJump_positive_probability⟩

end ProSto.Poisson
