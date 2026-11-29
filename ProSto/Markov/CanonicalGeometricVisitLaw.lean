import ProSto.Markov.CanonicalMarkovGHSource
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Geometric

/-! The geometric law of the actual return count, ch-markov.tex:825–828.
The strong Markov and marginal identities below are derived for the canonical
source process from its stochastic transition kernel. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- A natural-valued encoding of the number of positive-time visits. On the
null infinite-visit event in the transient case the encoding is zero. -/
def sourceReturnFailures {E : Type*} [DecidableEq E] (x : E) (ω : ℕ → E) : ℕ :=
  ⌊(pathVisitCountAfterZero x ω).toReal⌋₊

theorem sourceAfterZeroCount_measurable
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (x : E) : Measurable (pathVisitCountAfterZero x) := by
  unfold pathVisitCountAfterZero
  apply Measurable.tsum
  intro n
  exact Measurable.ite ((measurableSet_singleton x).preimage (measurable_pi_apply (n+1)))
    measurable_const measurable_const

theorem sourceReturnFailures_measurable
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (x : E) : Measurable (sourceReturnFailures x) :=
  ((sourceAfterZeroCount_measurable x).ennreal_toReal).nat_floor

/-- A finite sum of unit occupation indicators is a natural number. -/
theorem sourceAfterZeroCount_eq_nat
    {E : Type*} [DecidableEq E] (x : E) (ω : ℕ → E)
    (h : pathVisitCountAfterZero x ω ≠ ∞) :
    pathVisitCountAfterZero x ω = (sourceReturnFailures x ω : ℝ≥0∞) := by
  classical
  let A : Set ℕ := {n | ω (n+1) = x}
  have hcard : pathVisitCountAfterZero x ω = A.encard := by
    change (∑' n : ℕ, if ω (n+1) = x then (1 : ℝ≥0∞) else 0) = _
    have hi : (fun n : ℕ => if ω (n+1) = x then (1 : ℝ≥0∞) else 0) =
        A.indicator (fun _ => (1 : ℝ≥0∞)) := by funext n; simp [A, Set.indicator]
    rw [hi, ← tsum_subtype A (fun _ : ℕ => (1 : ℝ≥0∞)), ENNReal.tsum_set_one]
  have hA : A.Finite := by
    by_contra hf
    have hi : A.Infinite := hf
    exact h (by rw [hcard, hi.encard_eq]; simp)
  have hc : pathVisitCountAfterZero x ω = (hA.toFinset.card : ℝ≥0∞) := by
    rw [hcard, hA.encard_eq_coe_toFinset_card]
    simp
  simp [sourceReturnFailures, hc]

/-- The strong Markov return-tail identity on the actual canonical chain. -/
theorem canonical_returnCount_tail
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) (n : ℕ) :
    (canonicalSourceLawFrom K hK x).measure (successiveReturnStage x n) =
      (canonicalReturnProbability K hK x x)^n := by
  exact successiveReturnStage_probability_eq_pow
    (fun z => (canonicalSourceLawFrom K hK z).measure) actualFirstReturn x
    (canonicalSourceLawFrom K hK x).probability actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK) n

/-- Infinite returns have probability zero in the transient case. -/
theorem canonical_afterZero_finite_ae
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hρ : canonicalReturnProbability K hK x x < 1) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, pathVisitCountAfterZero x ω ≠ ∞ := by
  rw [ae_iff]
  simp only [not_not]
  change (canonicalSourceLawFrom K hK x).measure {ω | pathVisitCountAfterZero x ω = ∞} = 0
  have he : {ω | pathVisitCountAfterZero x ω = ∞} = pathInfiniteVisitsSet x := by
    ext ω
    exact (pathInfiniteVisits_iff_afterZero_count_eq_top x ω).symm
  rw [he]
  exact (canonical_markovGH_source_theorem K hK).2.1 x hρ

/-- Tails of the actual finite natural encoding have the geometric form. -/
theorem canonical_returnFailures_tail
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hρ : canonicalReturnProbability K hK x x < 1) (n : ℕ) :
    (canonicalSourceLawFrom K hK x).measure {ω | n ≤ sourceReturnFailures x ω} =
      (canonicalReturnProbability K hK x x)^n := by
  rw [← canonical_returnCount_tail K hK x n]
  apply measure_congr
  filter_upwards [canonical_afterZero_finite_ae K hK x hρ] with ω hω
  apply propext
  change (n ≤ sourceReturnFailures x ω) ↔ (n : ℝ≥0∞) ≤ pathVisitCountAfterZero x ω
  rw [sourceAfterZeroCount_eq_nat x ω hω]
  norm_cast

/-- Exact atom probabilities, obtained by subtracting two adjacent return tails. -/
theorem canonical_returnFailures_atom
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hρ : canonicalReturnProbability K hK x x < 1) (n : ℕ) :
    (canonicalSourceLawFrom K hK x).measure {ω | sourceReturnFailures x ω = n} =
      (canonicalReturnProbability K hK x x)^n * (1-canonicalReturnProbability K hK x x) := by
  let P := (canonicalSourceLawFrom K hK x).measure
  letI : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
  have he : {ω | sourceReturnFailures x ω = n} =
      {ω | n ≤ sourceReturnFailures x ω} \ {ω | n+1 ≤ sourceReturnFailures x ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    omega
  have hm : MeasurableSet {ω | n+1 ≤ sourceReturnFailures x ω} :=
    measurableSet_le measurable_const (sourceReturnFailures_measurable x)
  rw [he, measure_sdiff (by intro ω hω; exact Nat.le_trans (Nat.le_succ n) hω) hm.nullMeasurableSet
    (measure_ne_top P _), canonical_returnFailures_tail K hK x hρ n,
    canonical_returnFailures_tail K hK x hρ (n+1), pow_succ]
  symm
  rw [ENNReal.mul_sub (fun _ _ => ENNReal.pow_ne_top
    (ne_of_lt (hρ.trans ENNReal.one_lt_top))), mul_one]

/-- The source geometric success parameter is the probability of no return. -/
def sourceEscapeParameter (ρ : ℝ≥0∞) : unitInterval :=
  ⟨(1-ρ).toReal, ENNReal.toReal_nonneg,
    by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top (tsub_le_self : 1-ρ ≤ (1 : ℝ≥0∞))
      simpa using h⟩

theorem sourceEscapeParameter_ne_zero {ρ : ℝ≥0∞} (hρ : ρ < 1) :
    sourceEscapeParameter ρ ≠ 0 := by
  intro h
  have he : (1-ρ).toReal = 0 := congrArg Subtype.val h
  exact (ENNReal.toReal_pos (ne_of_gt (tsub_pos_iff_lt.mpr hρ))
    (ENNReal.sub_ne_top ENNReal.one_ne_top)).ne' he

/-- The genuine finite return count has Mathlib's failure-count geometric law. -/
theorem canonical_returnFailures_law
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hρ : canonicalReturnProbability K hK x x < 1) :
    ((canonicalSourceLawFrom K hK x).measure).map (sourceReturnFailures x) =
      geometricMeasure (sourceEscapeParameter (canonicalReturnProbability K hK x x)) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (sourceReturnFailures_measurable x) (measurableSet_singleton n)]
  change (canonicalSourceLawFrom K hK x).measure {ω | sourceReturnFailures x ω = n} = _
  rw [canonical_returnFailures_atom K hK x hρ n,
    geometricMeasure_singleton (sourceEscapeParameter_ne_zero hρ)]
  have hrTop : canonicalReturnProbability K hK x x ≠ ∞ := ne_of_lt (hρ.trans ENNReal.one_lt_top)
  have he : 1 - (sourceEscapeParameter (canonicalReturnProbability K hK x x) : ℝ) =
      (canonicalReturnProbability K hK x x).toReal := by
    simp [sourceEscapeParameter, ENNReal.toReal_sub_of_le hρ.le ENNReal.one_ne_top]
  rw [he, ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg _), ENNReal.ofReal_pow
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hrTop]
  congr 1
  exact (ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)).symm

/-- Including the initial visit gives exactly the course's geometric law on
positive integers. This is a law of the actual extended occupation count. -/
theorem canonical_totalVisits_geometric_law
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hρ : canonicalReturnProbability K hK x x < 1) :
    ((canonicalSourceLawFrom K hK x).measure).map (pathVisitCount x) =
      (geometricMeasure (sourceEscapeParameter (canonicalReturnProbability K hK x x))).map
        (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞)) := by
  let P := (canonicalSourceLawFrom K hK x).measure
  letI : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
  have hinit : ∀ᵐ ω ∂P, ω 0 = x := by
    apply (prob_compl_eq_zero_iff ((measurableSet_singleton x).preimage
      (measurable_pi_apply 0))).mpr
    change P {ω | ω 0 = x} = 1
    simpa [P, countableKernelPower] using canonicalSourceLawFrom_marginal K hK x 0 x
  have hc : pathVisitCount x =ᵐ[P]
      (fun ω => ((sourceReturnFailures x ω + 1 : ℕ) : ℝ≥0∞)) := by
    filter_upwards [hinit, canonical_afterZero_finite_ae K hK x hρ] with ω hi hf
    rw [pathVisitCount_eq_timeZero_add_afterZero, ite_eq_left hi, sourceAfterZeroCount_eq_nat x ω hf]
    simp [add_comm]
  calc
    P.map (pathVisitCount x) = P.map (fun ω => ((sourceReturnFailures x ω+1:ℕ):ℝ≥0∞)) :=
      Measure.map_congr hc
    _ = (P.map (sourceReturnFailures x)).map (fun n : ℕ => ((n+1:ℕ):ℝ≥0∞)) :=
      (Measure.map_map (measurable_of_countable (fun n : ℕ => ((n+1:ℕ):ℝ≥0∞)))
        (sourceReturnFailures_measurable x)).symm
    _ = _ := by rw [canonical_returnFailures_law K hK x hρ]

/-- The actual mean total visit count is the source Green potential and
its literal reciprocal formula. -/
theorem canonical_totalVisits_mean
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hρ : canonicalReturnProbability K hK x x < 1) :
    (∫⁻ ω, pathVisitCount x ω ∂(canonicalSourceLawFrom K hK x).measure) =
      kernelGreenPotential K x x ∧
    kernelGreenPotential K x x = (1-canonicalReturnProbability K hK x x)⁻¹ := by
  constructor
  · exact pathGreenPotential_eq_kernelGreenPotential K
      (fun z => (canonicalSourceLawFrom K hK z).measure) (canonicalSourceLawFrom_marginal K hK) x x
  · exact kernelGreenPotential_eq_geometric_return_mean K
      (fun z => (canonicalSourceLawFrom K hK z).measure) actualFirstReturn x
      (canonicalSourceLawFrom K hK x).probability actualFirstReturn_isFirstHitFamily
      (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK)
      (canonicalSourceLawFrom_marginal K hK) hρ

/-- The escape parameter has the literal real value printed in the course. -/
theorem sourceEscapeParameter_val {ρ : ℝ≥0∞} (hρ : ρ ≤ 1) :
    (sourceEscapeParameter ρ : ℝ) = 1-ρ.toReal := by
  simp [sourceEscapeParameter, ENNReal.toReal_sub_of_le hρ ENNReal.one_ne_top]

/-- The geometric parameter stays strictly positive, including the degenerate
escape-with-certainty case, whose parameter is one rather than zero. -/
theorem sourceEscapeParameter_pos {ρ : ℝ≥0∞} (hρ : ρ < 1) :
    0 < (sourceEscapeParameter ρ : ℝ) :=
  ENNReal.toReal_pos (ne_of_gt (tsub_pos_iff_lt.mpr hρ))
    (ENNReal.sub_ne_top ENNReal.one_ne_top)

@[simp] theorem sourceEscapeParameter_zero : sourceEscapeParameter 0 = 1 := by
  apply Subtype.ext
  simp [sourceEscapeParameter]

end ProSto.Markov
