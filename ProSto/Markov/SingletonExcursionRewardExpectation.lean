import ProSto.Markov.ActualSingletonExcursionRewards
import ProSto.Markov.InvariantOccupationRepresentation

/-! Source `lgn-markov`: actual first-excursion expectation equals integration
against the return occupation measure, by nonnegative Tonelli. Integrability
of the excursion reward is derived from state-space integrability. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def returnOccupationMeasure (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) : Measure E :=
  Measure.sum fun y => canonicalReturnOccupationWeight K hK x y • Measure.dirac y

def nonnegativeFirstExcursionReward (x : E) (f : E → ℝ) (ω : ℕ → E) : ℝ≥0∞ :=
  ∑' n : ℕ, if beforeReturnTime (actualFirstReturn x) n ω then ENNReal.ofReal (f (ω n)) else 0

theorem actualVisitsBeforeReturn_measurable (x y : E) :
    Measurable (visitsBeforeReturn (fun n ω => ω n) (actualFirstReturn x) y) := by
  apply Measurable.tsum
  intro n
  exact Measurable.ite ((measurableSet_before_actualFirstReturn x n).inter
    ((measurableSet_singleton y).preimage (measurable_pi_apply n))) measurable_const measurable_const

/-- State occupation decomposes the literal nonnegative excursion reward. -/
theorem nonnegativeFirstExcursionReward_eq_stateOccupation (x : E) (f : E → ℝ) (ω : ℕ → E) :
    nonnegativeFirstExcursionReward x f ω =
      ∑' y : E, ENNReal.ofReal (f y) * visitsBeforeReturn (fun n ω => ω n) (actualFirstReturn x) y ω := by
  unfold nonnegativeFirstExcursionReward visitsBeforeReturn
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  by_cases hn : beforeReturnTime (actualFirstReturn x) n ω
  · simp only [hn, true_and, ite_true]
    symm
    rw [tsum_eq_single (ω n)]
    · simp
    · intro y hy
      simp [Ne.symm hy]
  · simp [hn]

theorem nonnegativeFirstExcursionReward_lintegral
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) (f : E → ℝ) :
    (∫⁻ ω, nonnegativeFirstExcursionReward x f ω ∂(canonicalSourceLawFrom K hK x).measure) =
      ∫⁻ y, ENNReal.ofReal (f y) ∂returnOccupationMeasure K hK x := by
  simp_rw [nonnegativeFirstExcursionReward_eq_stateOccupation]
  rw [lintegral_tsum (fun y => ((actualVisitsBeforeReturn_measurable x y).const_mul _).aemeasurable)]
  simp_rw [lintegral_const_mul _ (actualVisitsBeforeReturn_measurable x _)]
  simp [returnOccupationMeasure, lintegral_sum_measure, canonicalReturnOccupationWeight,
    meanVisitsBeforeReturn, mul_comm]

/-- At a finite return, the extended reward is the ofReal of the literal
finite real sum. The source nonnegativity assumption is used here. -/
theorem nonnegativeFirstExcursionReward_of_hit (x : E) (f : E → ℝ)
    (hf : ∀ y, 0 ≤ f y) (ω : ℕ → E) (u : ℕ) (hu : actualFirstReturn x ω = some u) :
    nonnegativeFirstExcursionReward x f ω = ENNReal.ofReal (pathRewardSum f u ω) := by
  unfold nonnegativeFirstExcursionReward
  have he : (fun n => if beforeReturnTime (actualFirstReturn x) n ω then ENNReal.ofReal (f (ω n)) else 0) =
      (Finset.range u : Set ℕ).indicator (fun n => ENNReal.ofReal (f (ω n))) := by
    funext n
    simp [beforeReturnTime, hu, Set.indicator]
  rw [he, ← sum_eq_tsum_indicator]
  exact (ENNReal.ofReal_sum_of_nonneg (fun n _ => hf (ω n))).symm

/-- The genuine extended excursion reward agrees almost surely with the
actual finite real first reward; recurrence justifies ignoring no-hit paths. -/
theorem singletonExcursionReward_zero_ofReal_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (fun ω => ENNReal.ofReal (singletonExcursionReward x f 0 ω)) =ᵐ[(canonicalSourceLawFrom K hK x).measure]
      nonnegativeFirstExcursionReward x f := by
  filter_upwards [(sourceStateRecurrent_iff_actual_return K hK x).mp hrec] with ω hω
  obtain ⟨u, hu⟩ := (actualFirstReturn_isSome_iff x ω).mpr hω
  have hu' : actualFirstPositiveSetHit {x} ω = some u := by rwa [actualFirstPositiveSetHit_singleton]
  rw [singletonExcursionReward_zero_of_hit x f ω u hu', nonnegativeFirstExcursionReward_of_hit x f hf ω u hu]

theorem singletonExcursionReward_zero_nonneg_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, 0 ≤ singletonExcursionReward x f 0 ω := by
  filter_upwards [(sourceStateRecurrent_iff_actual_return K hK x).mp hrec] with ω hω
  obtain ⟨u, hu⟩ := (actualFirstReturn_isSome_iff x ω).mpr hω
  have hu' : actualFirstPositiveSetHit {x} ω = some u := by rwa [actualFirstPositiveSetHit_singleton]
  rw [singletonExcursionReward_zero_of_hit x f ω u hu']
  exact Finset.sum_nonneg fun i _ => hf (ω i)

/-- No return-mean integrability is assumed: state-space integrability alone
controls the reward even in a null recurrent chain. -/
theorem singletonExcursionReward_zero_integrable_nonneg
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hInt : Integrable f (returnOccupationMeasure K hK x)) :
    Integrable (singletonExcursionReward x f 0) (canonicalSourceLawFrom K hK x).measure := by
  refine ⟨(singletonExcursionReward_measurable x f 0).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (singletonExcursionReward_zero_nonneg_ae K hK x hrec f hf)).mpr
  rw [lintegral_congr_ae (singletonExcursionReward_zero_ofReal_ae K hK x hrec f hf),
    nonnegativeFirstExcursionReward_lintegral]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).mp hInt.hasFiniteIntegral

/-- Literal source E(Z₁)=μ_x f, with both sides genuine integrable integrals. -/
theorem singletonExcursionReward_zero_integral_nonneg
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hInt : Integrable f (returnOccupationMeasure K hK x)) :
    (∫ ω, singletonExcursionReward x f 0 ω ∂(canonicalSourceLawFrom K hK x).measure) =
      ∫ y, f y ∂returnOccupationMeasure K hK x := by
  have hi := singletonExcursionReward_zero_integrable_nonneg K hK x hrec f hf hInt
  have he := ofReal_integral_eq_lintegral_ofReal hi (singletonExcursionReward_zero_nonneg_ae K hK x hrec f hf)
  rw [lintegral_congr_ae (singletonExcursionReward_zero_ofReal_ae K hK x hrec f hf),
    nonnegativeFirstExcursionReward_lintegral,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hf)] at he
  have h1 := integral_nonneg_of_ae (singletonExcursionReward_zero_nonneg_ae K hK x hrec f hf)
  have h2 := integral_nonneg_of_ae (μ := returnOccupationMeasure K hK x) (ae_of_all _ hf)
  simpa only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] using congrArg ENNReal.toReal he

end ProSto.Markov
