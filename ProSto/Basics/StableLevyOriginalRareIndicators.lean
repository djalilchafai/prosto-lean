import ProSto.Basics.StableLevyRareJumpMarkLaw
import ProSto.Poisson.BernoulliPoissonSourceBinomialSum

/-! Actual large-jump indicators and counts of the original iid array.
Their Bernoulli/binomial laws and row independence are derived by mapping
the primitive variables, with no count, stopping-time or Poisson contract.
Zero/one probabilities and empty prefixes remain actual total laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ProbabilityTheory BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalRareIndicator {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n k : ℕ) (ω : Ω) : ℕ :=
  (stableLevyLargeJumpEvent (a n) ε).indicator (fun _ => (1 : ℕ)) (X k ω)

theorem stableLevyOriginalRareIndicator_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (a : ℕ → ℝ) (ε : ℝ) (n k : ℕ) : Measurable (stableLevyOriginalRareIndicator X a ε n k) :=
  (measurable_const.indicator (stableLevyLargeJumpEvent_measurable _ _)).comp (hm k)

theorem stableLevyOriginalRareIndicator_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k, HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n k : ℕ) :
    HasLaw (stableLevyOriginalRareIndicator X a ε n k) (Ber((1 : ℕ),0,stableLevyRareJumpProbability μ a ε n)) P := by
  have hh : HasLaw ((stableLevyLargeJumpEvent (a n) ε).indicator (fun _ => (1 : ℕ)))
      (Ber((1 : ℕ),0,stableLevyRareJumpProbability μ a ε n)) μ :=
    hasLaw_indicator_bernoulliMeasure 1 (stableLevyLargeJumpEvent_measurable _ _).nullMeasurableSet
  exact hh.fun_comp (hl k)

theorem stableLevyOriginalRareIndicator_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : iIndepFun (stableLevyOriginalRareIndicator X a ε n) P :=
  hi.comp (fun _ => (stableLevyLargeJumpEvent (a n) ε).indicator (fun _ => (1 : ℕ)))
    (fun _ => measurable_const.indicator (stableLevyLargeJumpEvent_measurable _ _))

def stableLevyOriginalRareCount {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n M : ℕ) (ω : Ω) : ℕ :=
  ∑ j : Fin M, stableLevyOriginalRareIndicator X a ε n j.val ω

theorem stableLevyOriginalRareCount_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (a : ℕ → ℝ) (ε : ℝ) (n M : ℕ) : Measurable (stableLevyOriginalRareCount X a ε n M) :=
  Finset.measurable_sum _ (fun j _ => stableLevyOriginalRareIndicator_measurable X hm a ε n j.val)

theorem stableLevyOriginalRareCount_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n M : ℕ) :
    HasLaw (stableLevyOriginalRareCount X a ε n M) (Bin(M,stableLevyRareJumpProbability μ a ε n)) P := by
  have hrow := stableLevyOriginalRareIndicator_independent P X hi a ε n
  have hf : iIndepFun (fun j : Fin M => stableLevyOriginalRareIndicator X a ε n j.val) P :=
    hrow.precomp Fin.val_injective
  change HasLaw (fun ω => ∑ j : Fin M, stableLevyOriginalRareIndicator X a ε n j.val ω)
    (Bin(M,stableLevyRareJumpProbability μ a ε n)) P
  simpa only [Fintype.card_fin] using ProSto.Poisson.sourceIidBernoulli_sum_hasLaw P
    (fun j : Fin M => stableLevyOriginalRareIndicator X a ε n j.val)
    (fun j => stableLevyOriginalRareIndicator_measurable X hm a ε n j.val)
    (stableLevyRareJumpProbability μ a ε n)
    (fun j => stableLevyOriginalRareIndicator_hasLaw P X μ hl a ε n j.val) hf

theorem stableLevyOriginalRareCount_empty {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω) : stableLevyOriginalRareCount X a ε n 0 ω = 0 := by
  simp [stableLevyOriginalRareCount]

end ProSto.Basics
