import ProSto.Poisson.InsuranceCompoundPoissonFullSourceTheorem
import ProSto.Poisson.InsurancePoissonRuinFullSourceTheorem
import ProSto.Poisson.InsuranceFortuneTrajectories
import ProSto.Poisson.InsuranceNestedTimeCountermodel
import ProSto.Poisson.SourcePoissonResidualPath

/-!
# Examen 2025-2026, exercice « Ruine »: modèle et TLC du processus composé

Source: examen-prosto-2025-2026.tex:105-119 (model) and 407-409 (solution of
question 3, CLT for `Z`). The model is the accepted original-space structure
`InsurancePoissonRuinDriftModel P E X rate mean second capital premium`, where
`rate` is the source intensity `μ` of the PPS, `mean` is the source `λ`,
`second` is the source `a = E(X₁²)`, `capital = c`, `premium = p`; the PPS is
the counting process of the iid `Exp(μ)` waits `E` (course definition,
ch-poisson.tex:322-328); claims `X_k` are indexed from zero.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}

/-- Non-vacuity: a genuine original model (iid `Exp(1)` waits, independent iid
`Exp(1)` claims, `μ = 1`, `λ = 1`, `a = 2`, `c = 0`, `p = 1`). -/
theorem source_exam2526_ruine_model_realization :
    InsurancePoissonRuinDriftModel InsuranceFortuneSignedCounterexample.P
      InsuranceFortuneSignedCounterexample.E InsuranceFortuneSignedCounterexample.V 1 1 2 0 1 :=
  InsuranceNestedTimeCountermodel.original_positive_model

/-- Lines 105-108: `Y_t = c + pt - Z_t`, `Z_t = ∑_{k=1}^{N_t} X_k`, both real random
variables for every `t ∈ ℝ₊`. -/
theorem source_exam2526_ruine_fortune
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ t : ℝ≥0,
      Measurable (insuranceCompoundPoissonSum E X t) ∧
      Measurable (fun ω => insuranceRuinFortune (fun i => E i ω) (fun i => X i ω)
        capital premium t) ∧
      ∀ ω, insuranceCompoundPoissonSum E X t ω =
          ∑ k ∈ Finset.range (sourcePoissonCount (fun i => E i ω) t), X k ω ∧
        insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium t =
          capital + premium * t - insuranceCompoundPoissonSum E X t ω := by
  intro t
  have hS := insuranceCompoundPoissonSum_measurable E X h.wait_measurable h.claim_measurable t
  refine ⟨hS, ?_, fun ω => ⟨rfl, rfl⟩⟩
  exact (measurable_const.sub hS : Measurable (fun ω => capital + premium * (t : ℝ) -
    insuranceCompoundPoissonSum E X t ω))

/-- Lines 110-112: the claims are iid, with mean `λ`, second moment `a = E(X₁²)`
and variance `a - λ² > 0`. -/
theorem source_exam2526_ruine_claims
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    iIndepFun X P ∧ (∀ n, IdentDistrib (X n) (X 0) P P) ∧
    (∀ n, MemLp (X n) 2 P) ∧
    (∀ n, (∫ ω, X n ω ∂P) = mean) ∧ (∀ n, (∫ ω, (X n ω)^2 ∂P) = second) ∧
    (∀ n, Var[X n; P] = second - mean^2) ∧ 0 < second - mean^2 := by
  have hL : ∀ n, MemLp (X n) 2 P := fun n =>
    (h.claim_identical n).symm.memLp_snd h.claim_memLp_two
  have hmean : ∀ n, (∫ ω, X n ω ∂P) = mean := fun n =>
    ((h.claim_identical n).integral_eq).trans h.claim_mean
  have hsec : ∀ n, (∫ ω, (X n ω)^2 ∂P) = second := fun n => by
    have := ((h.claim_identical n).comp (measurable_id.pow_const 2)).integral_eq
    simpa [Function.comp_def] using this.trans h.claim_second
  refine ⟨h.claim_independent, h.claim_identical, hL, hmean, hsec, fun n => ?_,
    h.claim_variance_pos⟩
  rw [variance_eq_sub (hL n)]
  have h1 : P[X n ^ 2] = second := by simpa [Pi.pow_apply] using hsec n
  rw [h1, hmean n]

/-- Lines 113-115: `N` is the PPS(0,μ) of jump times `T_n` (`T_0 = 0`): the counting
process of the strictly increasing arrival times of the iid `Exp(μ)` waits, with
`N_t ∼ Poi(μt)`, and `N` is independent of the claims `X`. -/
theorem source_exam2526_ruine_count
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ ω, sourcePoissonArrival (fun i => E i ω) 0 = 0) ∧
    (∀ n, HasLaw (E n) (expMeasure rate) P) ∧ iIndepFun E P ∧
    (∀ t : ℝ≥0, HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (poissonMeasure ⟨rate * t, mul_nonneg h.rate_pos.le t.prop⟩) P) ∧
    (∀ᵐ ω ∂P, StrictMono (sourcePoissonArrival (fun i => E i ω)) ∧
      ∀ (t : ℝ≥0) (n : ℕ), sourcePoissonCount (fun i => E i ω) t = n ↔
        sourcePoissonArrival (fun i => E i ω) n ≤ t ∧
          (t : ℝ) < sourcePoissonArrival (fun i => E i ω) (n + 1)) ∧
    IndepFun (fun ω n => X n ω) (fun ω => sourcePoissonPath (fun n => E n ω)) P := by
  refine ⟨fun ω => by simp [sourcePoissonArrival], h.wait_law, h.wait_independent,
    fun t => sourcePoisson_count_has_poisson_law P E h.wait_measurable rate h.rate_pos
      h.wait_law h.wait_independent t t.prop, ?_, h.process_independent⟩
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent]
    with ω hω
  exact ⟨sourcePoissonArrival_strictMono _ hω.1,
    fun t n => sourcePoissonCount_eq_iff_bracket _ t t.prop hω.1 hω.2 n⟩

/-- Line 116: `p > 0` is the deterministic premium rate per unit time: between two
successive claims the fortune grows with slope `p`. -/
theorem source_exam2526_ruine_premium
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    0 < premium ∧
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0),
      sourcePoissonArrival (fun i => E i ω) n ≤ t ∧
        (t : ℝ) < sourcePoissonArrival (fun i => E i ω) (n + 1) →
      insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium t =
        capital + premium * t - ∑ i ∈ Finset.range n, X i ω := by
  refine ⟨h.premium_pos, ?_⟩
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent]
    with ω hω
  intro n t ht
  exact insuranceFortune_affine_cell _ _ capital premium hω.1 hω.2 n t ht

/-- Line 117: `c ≥ 0` is the deterministic initial capital: `Y_0 = c` a.s. -/
theorem source_exam2526_ruine_capital
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    0 ≤ capital ∧
    ∀ᵐ ω ∂P, insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium 0 =
      capital := by
  refine ⟨h.capital_nonneg, ?_⟩
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent]
    with ω hω
  have h0 := insuranceFortune_affine_cell _ (fun i => X i ω) capital premium hω.1 hω.2 0 0
    ⟨by simp [sourcePoissonArrival], by simpa [sourcePoissonArrival] using hω.1 0⟩
  simpa using h0

/-- Line 119: the ruin time `τ = inf{t ≥ 0 : Y_t < 0}` (with `inf ∅ = ∞`); the event
`{τ < ∞}` is an event of the original (completed) space. -/
theorem source_exam2526_ruine_time
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ ω, insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium =
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
        {t | insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium t < 0})) ∧
    NullMeasurableSet {ω |
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} P :=
  ⟨fun _ => insuranceRuinTime_eq_sInf _ _ _ _,
    (insurancePoissonRuin_full_source_theorem P E X h.wait_measurable h.claim_measurable rate
      h.rate_pos h.wait_law h.wait_independent capital premium h.capital_nonneg
      h.premium_pos).2.1⟩

/-- Solution 407-409: the CLT for `Z`, `√t (Z_t/t - μλ) → N(0, μa)` in law, together
with the characteristic function `φ_{Z_t}(θ) = exp(μt(φ_{X₁}(θ) - 1))` used for it. -/
theorem source_exam2526_ruine_compound_clt
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ (t : ℝ≥0) (θ : ℝ), charFun (P.map (insuranceCompoundPoissonSum E X t)) θ =
      Complex.exp ((rate * t : ℂ) * (charFun (P.map (X 0)) θ - 1))) ∧
    Tendsto (fun t : ℝ≥0 => insuranceCompoundPoissonFluctuationLaw P E X
      h.wait_measurable h.claim_measurable rate mean t) atTop
      (𝓝 (gaussianReal 0 (Real.toNNReal (rate * second))).toProbabilityMeasure) :=
  ⟨h.compound_sum_charFun, h.compound_centralLimit⟩

end ProSto.Poisson
