import ProSto.Basics.StableLevyM1CappedIncrementMean

/-! The actual horizon-weighted capped final increment is jointly
measurable and integrable. Fubini and the actual increment laws derive
its expectation exactly; no first moment is required. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1OriginalIntegratedLastIncrement {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ H,min 1 |stableLevyM1OriginalLastIncrement X μ a n H ω| ∂stableLevyLocalJ1HorizonLaw

theorem stableLevyM1OriginalLastIncrement_joint_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (fun z : Ω×ℝ≥0 => min 1 |stableLevyM1OriginalLastIncrement X μ a n z.2 z.1|) := by
  have hEval : Measurable (fun z : Ω×ℕ => X z.2 z.1) := measurable_from_prod_countable_left hm
  have hIndex : Measurable (fun z : Ω×ℝ≥0 => ProSto.Brownian.donskerFloorClock n z.2) :=
    (show Measurable (fun z : Ω×ℝ≥0 => (n : ℝ)*(z.2 : ℝ)) by fun_prop).nat_floor
  exact measurable_const.min (((hEval.comp (measurable_fst.prodMk hIndex)).div_const _).sub_const _).abs

theorem stableLevyM1OriginalLastIncrement_horizon_integrable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    Integrable (fun H => min 1 |stableLevyM1OriginalLastIncrement X μ a n H ω|) stableLevyLocalJ1HorizonLaw := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    ((stableLevyM1OriginalLastIncrement_joint_measurable X hm μ a n).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall (fun H => by
    change ‖min 1 |stableLevyM1OriginalLastIncrement X μ a n H ω|‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg _))]
    exact min_le_left _ _)

theorem stableLevyM1OriginalLastIncrement_product_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Integrable (fun z : Ω×ℝ≥0 => min 1 |stableLevyM1OriginalLastIncrement X μ a n z.2 z.1|)
      (P.prod stableLevyLocalJ1HorizonLaw) := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) (stableLevyM1OriginalLastIncrement_joint_measurable X hm μ a n).aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg _))]
    exact min_le_left _ _)

theorem stableLevyM1OriginalIntegratedLastIncrement_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Integrable (stableLevyM1OriginalIntegratedLastIncrement X μ a n) P :=
  (stableLevyM1OriginalLastIncrement_product_integrable P X hm μ a n).integral_prod_left

theorem stableLevyM1OriginalIntegratedLastIncrement_expectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ) (n : ℕ) :
    (∫ ω,stableLevyM1OriginalIntegratedLastIncrement X μ a n ω ∂P) = stableLevyM1CappedIncrementMean μ a n := by
  change (∫ ω,∫ H,min 1 |stableLevyM1OriginalLastIncrement X μ a n H ω| ∂stableLevyLocalJ1HorizonLaw ∂P) = _
  rw [integral_integral_swap (stableLevyM1OriginalLastIncrement_product_integrable P X hm μ a n)]
  simp_rw [stableLevyM1OriginalLastIncrement_integral P X μ hl a n]
  simp only [integral_const,probReal_univ,one_smul]

end ProSto.Basics
