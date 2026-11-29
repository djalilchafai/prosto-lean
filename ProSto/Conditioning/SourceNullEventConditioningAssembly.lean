import ProSto.Conditioning.SourceNullEventConditioningNonUniversal
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Completion of the one-dimensional non-universality assertion in
ch-conditionnement.tex:991–996, claim-991-160. Preserve the earlier computation
module unchanged. Both conditioning families decrease to exactly {1/2}.
The assembled endpoint uses actual expectations of a bounded measurable test
under event-conditioned probability measures, with X=Y=id on uniform [0,1].
The separate sphere/great-circle example (claim-991-161) is outside scope. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceNullConditioningTest : ℝ → ℝ := sourcePositiveSide.indicator (fun _ => 1)

theorem sourceConditioningSets_antitone :
    Antitone sourceSymmetricConditioningSet ∧ Antitone sourceAsymmetricConditioningSet := by
  have hr : Antitone sourceNullEventConditioningRadius := by
    intro m n hmn
    dsimp [sourceNullEventConditioningRadius]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmn 4
  constructor <;> intro m n hmn x hx
  · have h := hr hmn
    simp only [sourceSymmetricConditioningSet, mem_Ioc] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  · have h := hr hmn
    simp only [sourceAsymmetricConditioningSet, mem_Ioc] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]

private theorem nullConditioning_intersection_of_shrinking (C : ℕ → Set ℝ)
    (hmem : ∀ n, (1/2 : ℝ) ∈ C n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      C n ⊆ Ioo (1/2-ε) (1/2+ε)) :
    (⋂ n, C n) = {(1/2 : ℝ)} := by
  ext x
  simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    have hpos : 0 < |x-1/2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hsmall |x-1/2| hpos)
    have hi := hn n le_rfl (hx n)
    have ha : |x-1/2| < |x-1/2| := abs_lt.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    exact (lt_irrefl _ ha)
  · rintro rfl
    exact hmem

theorem sourceConditioningSets_intersection_singleton :
    (⋂ n, sourceSymmetricConditioningSet n) = {(1/2 : ℝ)} ∧
    (⋂ n, sourceAsymmetricConditioningSet n) = {(1/2 : ℝ)} := by
  constructor
  · exact nullConditioning_intersection_of_shrinking _
      (fun n => (sourceConditioningSets_contain_null_point n).1)
      (fun ε hε => (sourceConditioningSets_shrink_to_point ε hε).1)
  · exact nullConditioning_intersection_of_shrinking _
      (fun n => (sourceConditioningSets_contain_null_point n).2)
      (fun ε hε => (sourceConditioningSets_shrink_to_point ε hε).2)

/-- The ratios in the original computation module are actual conditional
expectations of the bounded test indicator, not a substituted numerical model. -/
theorem sourceNullConditioning_expectation_eq_ratio (C : Set ℝ) :
    (∫ x, sourceNullConditioningTest x ∂(cond sourceUnitIntervalLebesgueLaw C)) =
      sourceConditionalEventRatio sourcePositiveSide C := by
  rw [sourceNullConditioningTest, integral_indicator_const (1 : ℝ)
    (show MeasurableSet sourcePositiveSide from measurableSet_Ioi)]
  simp only [smul_eq_mul, mul_one]
  change (cond sourceUnitIntervalLebesgueLaw C sourcePositiveSide).toReal = _
  rw [cond_apply' (show MeasurableSet sourcePositiveSide from measurableSet_Ioi),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [sourceConditionalEventRatio, div_eq_mul_inv, inter_comm, mul_comm]

theorem sourceNullConditioning_probability_and_integrable (C : Set ℝ)
    (hC : 0 < sourceUnitIntervalLebesgueLaw C) :
    IsProbabilityMeasure (cond sourceUnitIntervalLebesgueLaw C) ∧
    Integrable sourceNullConditioningTest (cond sourceUnitIntervalLebesgueLaw C) := by
  letI := sourceUnitIntervalLebesgueLaw_isProbability
  have hp := cond_isProbabilityMeasure (μ := sourceUnitIntervalLebesgueLaw) (ne_of_gt hC)
  letI := hp
  refine ⟨hp, ?_⟩
  exact (integrable_const (1 : ℝ)).indicator
    (show MeasurableSet sourcePositiveSide from measurableSet_Ioi)

/-- Full literal one-dimensional counterexample to universality of null-event
conditioning limits. The probability law, bounded measurable test, decreasing
measurable positive-mass approximations, singleton intersections and unequal
limits are all supplied without hypotheses. Observation and variable are the
identity, so conditioning on Y in C is precisely event conditioning on C. -/
theorem source_nullEventConditioning_nonuniversal_assembled :
    IsProbabilityMeasure sourceUnitIntervalLebesgueLaw ∧
    Measurable sourceNullConditioningTest ∧
    (∀ x, 0 ≤ sourceNullConditioningTest x ∧ sourceNullConditioningTest x ≤ 1) ∧
    sourceUnitIntervalLebesgueLaw {(1/2 : ℝ)} = 0 ∧
    Antitone sourceSymmetricConditioningSet ∧ Antitone sourceAsymmetricConditioningSet ∧
    (⋂ n, sourceSymmetricConditioningSet n) = {(1/2 : ℝ)} ∧
    (⋂ n, sourceAsymmetricConditioningSet n) = {(1/2 : ℝ)} ∧
    (∀ n, MeasurableSet (sourceSymmetricConditioningSet n) ∧
      MeasurableSet (sourceAsymmetricConditioningSet n) ∧
      0 < sourceUnitIntervalLebesgueLaw (sourceSymmetricConditioningSet n) ∧
      0 < sourceUnitIntervalLebesgueLaw (sourceAsymmetricConditioningSet n) ∧
      IsProbabilityMeasure (cond sourceUnitIntervalLebesgueLaw (sourceSymmetricConditioningSet n)) ∧
      IsProbabilityMeasure (cond sourceUnitIntervalLebesgueLaw (sourceAsymmetricConditioningSet n)) ∧
      Integrable sourceNullConditioningTest (cond sourceUnitIntervalLebesgueLaw
        (sourceSymmetricConditioningSet n)) ∧
      Integrable sourceNullConditioningTest (cond sourceUnitIntervalLebesgueLaw
        (sourceAsymmetricConditioningSet n))) ∧
    Tendsto (fun n => ∫ x, sourceNullConditioningTest x
      ∂(cond sourceUnitIntervalLebesgueLaw (sourceSymmetricConditioningSet n))) atTop (𝓝 (1/2 : ℝ)) ∧
    Tendsto (fun n => ∫ x, sourceNullConditioningTest x
      ∂(cond sourceUnitIntervalLebesgueLaw (sourceAsymmetricConditioningSet n))) atTop (𝓝 (2/3 : ℝ)) ∧
    (1/2 : ℝ) ≠ 2/3 := by
  refine ⟨sourceUnitIntervalLebesgueLaw_isProbability, ?_, ?_, sourceNullEventPoint_has_zero_mass,
    sourceConditioningSets_antitone.1, sourceConditioningSets_antitone.2,
    sourceConditioningSets_intersection_singleton.1, sourceConditioningSets_intersection_singleton.2,
    ?_, ?_, ?_, by norm_num⟩
  · exact measurable_const.indicator (show MeasurableSet sourcePositiveSide from measurableSet_Ioi)
  · intro x
    by_cases hx : x ∈ sourcePositiveSide <;> simp [sourceNullConditioningTest, hx]
  · intro n
    exact ⟨measurableSet_Ioc, measurableSet_Ioc,
      (sourceConditioningSets_have_positive_measure n).1,
      (sourceConditioningSets_have_positive_measure n).2,
      (sourceNullConditioning_probability_and_integrable _
        (sourceConditioningSets_have_positive_measure n).1).1,
      (sourceNullConditioning_probability_and_integrable _
        (sourceConditioningSets_have_positive_measure n).2).1,
      (sourceNullConditioning_probability_and_integrable _
        (sourceConditioningSets_have_positive_measure n).1).2,
      (sourceNullConditioning_probability_and_integrable _
        (sourceConditioningSets_have_positive_measure n).2).2⟩
  · simp_rw [sourceNullConditioning_expectation_eq_ratio]
    exact source_null_event_conditioning_limits_differ.1
  · simp_rw [sourceNullConditioning_expectation_eq_ratio]
    exact source_null_event_conditioning_limits_differ.2.1

end ProSto.Conditioning
