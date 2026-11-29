import ProSto.Poisson.InsuranceNestedTimeCountermodel

/-! Explicitly labelled corrected companion to the false nested-time term
in exam2025:429. `Z_(T_n)` is the actual time-indexed compound process;
its value is the sum of the first n claims. The literal `Z_(N_(T_n))`
is separately refuted in the actual original model. The valid embedded-walk
and ruin-event conclusions are preserved, including n0. No TeX is edited. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- The correct time evaluation and source embedded-walk identity, pathwise. -/
theorem insuranceNestedTime_corrected_embedding
    {Ω : Type*} (E X : ℕ → Ω → ℝ) (capital premium : ℝ) (ω : Ω)
    (hw : ∀ i, 0 < E i ω)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival (fun i => E i ω) n) (n : ℕ) :
    let T : ℝ≥0 := ⟨sourcePoissonArrival (fun i => E i ω) n,
      Finset.sum_nonneg (fun i _ => (hw i).le)⟩
    insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium T =
      capital+premium*(T:ℝ)-insuranceCompoundPoissonSum E X T ω ∧
    insuranceCompoundPoissonSum E X T ω = ∑ i ∈ Finset.range n, X i ω ∧
    insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium T =
      capital-insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n := by
  dsimp only
  let T : ℝ≥0 := ⟨sourcePoissonArrival (fun i => E i ω) n,
      Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have hc : sourcePoissonCount (fun i => E i ω) T = n := by
    apply (sourcePoissonCount_eq_iff_bracket _ _ T.prop hw hu n).mpr
    exact ⟨le_rfl,sourcePoissonArrival_strictMono _ hw (Nat.lt_succ_self n)⟩
  refine ⟨rfl, ?_, ?_⟩
  · change (∑ i ∈ Finset.range (sourcePoissonCount (fun i => E i ω) T), X i ω) = _
    rw [hc]
  · change capital+premium*(T:ℝ)-(∑ i ∈ Finset.range (sourcePoissonCount (fun i => E i ω) T),X i ω) = _
    rw [hc, insuranceRuinWalk_eq_sum_sub_arrival]
    change capital+premium*sourcePoissonArrival (fun i => E i ω) n-_ = _
    ring

theorem InsurancePoissonRuinDriftModel.nestedTime_corrected_companion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ᵐ ω ∂P, ∀ n : ℕ, ∃ T : ℝ≥0,
      (T:ℝ) = sourcePoissonArrival (fun i => E i ω) n ∧
      insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium T =
        capital+premium*(T:ℝ)-insuranceCompoundPoissonSum E X T ω ∧
      insuranceCompoundPoissonSum E X T ω = ∑ i ∈ Finset.range n, X i ω ∧
      insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium T =
        capital-insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n) ∧
    (∀ᵐ ω ∂P,
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤ ↔
        (capital : EReal) < insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) premium) ∧
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} =
      P {ω | (capital : EReal) < insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) premium} := by
  have hc := sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent
  have hr := insurancePoissonRuin_full_source_theorem P E X h.wait_measurable h.claim_measurable
    rate h.rate_pos h.wait_law h.wait_independent capital premium h.capital_nonneg h.premium_pos
  refine ⟨?_,hr.1,hr.2.2⟩
  filter_upwards [hc] with ω hw n
  exact ⟨⟨sourcePoissonArrival (fun i => E i ω) n,
      Finset.sum_nonneg (fun i _ => (hw.1 i).le)⟩,rfl,
    insuranceNestedTime_corrected_embedding E X capital premium ω hw.1 hw.2 n⟩

/-- Source resolution: primitive countermodel plus a labelled corrected companion. -/
theorem insuranceNestedTime_source_resolution :
    InsurancePoissonRuinDriftModel
      InsuranceFortuneSignedCounterexample.P InsuranceFortuneSignedCounterexample.E
      InsuranceFortuneSignedCounterexample.V 1 1 2 0 1 ∧
    ¬ (∀ᵐ ω ∂InsuranceFortuneSignedCounterexample.P,
      insuranceRuinFortune (fun i => InsuranceFortuneSignedCounterexample.E i ω)
        (fun i => InsuranceFortuneSignedCounterexample.V i ω) 0 1
        (InsuranceNestedTimeCountermodel.firstArrival ω) =
      insuranceNestedTimeLiteralRhs InsuranceFortuneSignedCounterexample.E
        InsuranceFortuneSignedCounterexample.V 0 1
        (InsuranceNestedTimeCountermodel.firstArrival ω) ω) :=
  ⟨InsuranceNestedTimeCountermodel.original_positive_model,
    InsuranceNestedTimeCountermodel.literal_nested_time_equality_not_ae⟩

end ProSto.Poisson
