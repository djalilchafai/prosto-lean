import ProSto.Poisson.InsurancePoissonRuinDriftRestart
import ProSto.Poisson.ExponentialMeasureMemoryless

/-! Positive safety from the actual first-arrival restart, used for the
source premium-above-mean clause (examen-prosto-2025-2026.tex:134–135).
The conditional atBot lemma here is a proof bridge; the source wrapper must
derive that limit from the original iid SLLN, not assume it. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- A probability-one union of countably many events has a nonnull member. -/
theorem insuranceRuinDrift_exists_nonnull_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℕ → ℝ) (h : ∀ᵐ ω ∂P, ∃ R : ℕ, ∀ n, B ω n ≤ (R:ℝ)) :
    ∃ R : ℕ, P {ω | ∀ n, B ω n ≤ (R:ℝ)} ≠ 0 := by
  by_contra! hz
  have hall : P {ω | ∃ R : ℕ, ∀ n, B ω n ≤ (R:ℝ)} = 1 := by
    have he : {ω | ∃ R : ℕ, ∀ n, B ω n ≤ (R:ℝ)} =ᵐ[P] univ := by
      filter_upwards [h] with ω hω
      exact propext (iff_true_intro hω)
    exact (measure_congr he).trans measure_univ
  have hzero : P {ω | ∃ R : ℕ, ∀ n, B ω n ≤ (R:ℝ)} = 0 := by
    simpa only [Set.iUnion_ofPred] using measure_iUnion_null hz
  rw [hzero] at hall
  exact zero_ne_one hall

/-- Negative actual walk drift and the original independent clock/claims
make survival have positive probability, even at capital0. -/
theorem insuranceRuinDrift_positive_safety_from_atBot
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hiE : iIndepFun E P)
    (hXE : IndepFun (fun ω n => X n ω) (fun ω n => E n ω) P)
    (c p : ℝ) (hc : 0 ≤ c) (hp : 0 < p)
    (hneg : ∀ᵐ ω ∂P, Tendsto (insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) p)
      atTop atBot) :
    0 < P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) c p = ⊤} := by
  let B (ω : Ω) (n : ℕ) := insuranceRuinRestartHeight
    (fun i => X i ω) (fun i => E (i+1) ω) p n
  have hbound : ∀ᵐ ω ∂P, ∃ R : ℕ, ∀ n, B ω n ≤ (R:ℝ) := by
    filter_upwards [hneg] with ω hω
    exact insuranceRuinDrift_restart_bounded_of_atBot _ _ p hω
  obtain ⟨R,hR⟩ := insuranceRuinDrift_exists_nonnull_bound P B hbound
  let A : Set (ℕ → ℝ) := {b | ∀ n, b n ≤ (R:ℝ)}
  have hA : MeasurableSet A := by
    simp only [A, ← Set.iInter_ofPred]
    exact MeasurableSet.iInter (fun n => measurableSet_le (measurable_pi_apply n) measurable_const)
  let t : ℝ := (R:ℝ)/p
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htail : P {ω | t < E 0 ω} ≠ 0 := by
    rw [(hlaw 0).measure_eq measurableSet_Ioi]
    change expMeasure rate (Ioi t) ≠ 0
    rw [ExponentialMeasureMemoryless.expMeasure_tail_formula rate hr t ht]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  let G : Set Ω := {ω | t < E 0 ω} ∩ {ω | ∀ n, B ω n ≤ (R:ℝ)}
  have hG : P G ≠ 0 := by
    have hi := insuranceRuinDrift_first_wait_independent_restart P E X hE hX hiE hXE p
    have he := hi.measure_inter_preimage_eq_mul (Ioi t) A measurableSet_Ioi hA
    change P G = P {ω | t < E 0 ω} * P {ω | ∀ n, B ω n ≤ (R:ℝ)} at he
    rw [he]
    exact mul_ne_zero htail hR
  have hle : P G ≤ P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) c p = ⊤} := by
    apply measure_mono_ae
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hiE] with ω hω hmem
    exact insuranceRuinDrift_safe_first_wait _ _ c p hc hp hω.1 hω.2 R hmem.2 hmem.1
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hG) hle

end ProSto.Poisson
