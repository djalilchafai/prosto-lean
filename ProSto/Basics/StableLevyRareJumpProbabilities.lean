import ProSto.Basics.StableLevyRareGeometricLimit
import ProSto.Basics.StableDomainOfAttractionRestrictedJumpWeakLimit

/-! Actual original-law large-jump probabilities, their rare-event rate,
and the resulting waiting-law contraction. All inputs are primitive tail
and normalization hypotheses; no Poisson, jump-time or path limit law is
assumed. Exceptional zero/one probabilities are handled by the all-row
geometric contraction and are not declared genuine geometric arrivals. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLargeJumpEvent (a ε : ℝ) : Set ℝ := {x | ε < |x/a|}

theorem stableLevyLargeJumpEvent_measurable (a ε : ℝ) : MeasurableSet (stableLevyLargeJumpEvent a ε) :=
  (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : ℝ => |x/a|))).measurableSet

def stableLevyRareJumpProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : unitInterval :=
  ⟨μ.real (stableLevyLargeJumpEvent (a n) ε),measureReal_nonneg,measureReal_le_one⟩

theorem stableLevyRareJumpProbability_eq_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ha : 0 < a n) :
    (stableLevyRareJumpProbability μ a ε n : ℝ) = stableDomainAbsoluteTail μ (ε*a n) := by
  change μ.real (stableLevyLargeJumpEvent (a n) ε) = μ.real {x : ℝ | ε*a n < |x|}
  congr 1
  ext x
  simp only [stableLevyLargeJumpEvent,mem_ofPred_eq,abs_div,abs_of_pos ha,lt_div_iff₀ ha]

theorem stableLevyRareJumpProbability_rate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ)*(stableLevyRareJumpProbability μ a ε n : ℝ)) atTop (𝓝 (ε^(-α))) := by
  simp_rw [stableLevyRareJumpProbability_eq_tail μ a ε _ (ha.positive _)]
  exact stableDomain_scaled_tail_limit μ h a ha ε hε

theorem stableLevyRareJumpProbability_waiting_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (ProSto.Poisson.sourceScaledPositiveGeometric (stableLevyRareJumpProbability μ a ε n) n).toProbabilityMeasure)
      atTop (𝓝 (ProSto.Poisson.sourceExponentialProbabilityLaw (ε^(-α)) (rpow_pos_of_pos hε _))) :=
  stableLevy_rare_geometric_law_limit _ _ (rpow_pos_of_pos hε _) (stableLevyRareJumpProbability_rate μ h a ha ε hε)

end ProSto.Basics
