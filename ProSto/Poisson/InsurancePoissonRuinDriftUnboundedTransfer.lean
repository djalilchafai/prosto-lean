import ProSto.Poisson.InsurancePoissonRuinFullSourceTheorem

/-!
# Conditional transfer from walk excursions to actual insurance ruin

Source: examen-prosto-2025-2026.tex:130–137. This support stage only transfers
unboundedness of the actual embedded walk through the actual Poisson clock.
It proves neither iid LIL nor the critical source clause. In the eventual
critical proof, the unboundedness premise must be supplied by a genuine LIL.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

/-- On a single probability-one set, every real initial capital is exceeded
by the actual walk and hence yields a finite actual ruin time. The original
claims need no extra moment or independence assumption for this transfer. -/
theorem insuranceRuinDrift_ae_all_capital_ruin_of_walk_unbounded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (premium : ℝ) (hp : 0 < premium)
    (hwalk : ∀ᵐ ω ∂P, ∀ capital : ℝ, ∃ n : ℕ,
      capital < insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n) :
    ∀ᵐ ω ∂P, ∀ capital : ℝ,
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤ := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind,hwalk] with ω hclock hω
  intro capital
  apply (insuranceRuin_pathwise_event _ _ capital premium hp.le hclock.1 hclock.2).mpr
  exact (insuranceRuinWalkSup_gt_iff _ _ capital premium).mpr (hω capital)

/-- The corresponding probability-one statement is conditional support,
not a source theorem asserting that a critical walk is unbounded. -/
theorem insuranceRuinDrift_probability_one_of_walk_unbounded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (premium : ℝ) (hp : 0 < premium)
    (hwalk : ∀ᵐ ω ∂P, ∀ capital : ℝ, ∃ n : ℕ,
      capital < insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n)
    (capital : ℝ) :
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} = 1 := by
  have hae := insuranceRuinDrift_ae_all_capital_ruin_of_walk_unbounded
    P E X rate hr hlaw hind premium hp hwalk
  have he : {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤}
      =ᵐ[P] univ := by
    filter_upwards [hae] with ω hω
    exact propext (iff_true_intro (hω capital))
  exact (measure_congr he).trans measure_univ

end ProSto.Poisson
