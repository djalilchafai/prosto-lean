import ProSto.Basics.StableDomainOfAttractionScaledSecondMoment
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.IdentDistrib

/-! Actual centered small increments on the original iid space. Their
independence, common law, L2 membership and mean zero are derived by
bounded truncation. No moment of the original heavy-tailed variables is
assumed, including at the zero row and zero cutoff. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalSmallTransform (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  stableDomainTruncate ε (x/a n)

def stableLevyOriginalSmallMean (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  ∫ x,stableLevyOriginalSmallTransform a ε n x ∂μ

def stableLevyOriginalSmallIncrement {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  stableLevyOriginalSmallTransform a ε n (X k ω)-stableLevyOriginalSmallMean μ a ε n

theorem stableLevyOriginalSmallTransform_measurable (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalSmallTransform a ε n) := (stableDomainTruncate_measurable ε).comp (measurable_id.div_const _)

theorem stableLevyOriginalSmallTransform_memLp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) : MemLp (stableLevyOriginalSmallTransform a ε n) 2 μ := by
  apply MemLp.of_bound (stableLevyOriginalSmallTransform_measurable a ε n).aestronglyMeasurable ε
  exact Eventually.of_forall (fun x => stableDomainTruncate_bound ε hε (x/a n))

theorem stableLevyOriginalSmallIncrement_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n k : ℕ) :
    Measurable (stableLevyOriginalSmallIncrement X μ a ε n k) :=
  ((stableLevyOriginalSmallTransform_measurable a ε n).comp (hm k)).sub_const _

theorem stableLevyOriginalSmallIncrement_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hi : iIndepFun X P) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    iIndepFun (stableLevyOriginalSmallIncrement X μ a ε n) P :=
  hi.comp (fun (_ : ℕ) (x : ℝ) => stableLevyOriginalSmallTransform a ε n x-stableLevyOriginalSmallMean μ a ε n)
    (fun _ => (stableLevyOriginalSmallTransform_measurable a ε n).sub_const _)

theorem stableLevyOriginalSmallIncrement_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n k : ℕ) :
    IdentDistrib (stableLevyOriginalSmallIncrement X μ a ε n k) (stableLevyOriginalSmallIncrement X μ a ε n 0) P P :=
  ((hl k).identDistrib (hl 0)).comp ((stableLevyOriginalSmallTransform_measurable a ε n).sub_const _)

theorem stableLevyOriginalSmallIncrement_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n k : ℕ) :
    MemLp (stableLevyOriginalSmallIncrement X μ a ε n k) 2 P :=
  ((hl k).memLp_comp (stableLevyOriginalSmallTransform_memLp μ a ε hε n)).sub (memLp_const _)

theorem stableLevyOriginalSmallIncrement_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n k : ℕ) :
    (∫ ω,stableLevyOriginalSmallIncrement X μ a ε n k ω ∂P) = 0 := by
  have hi := ((hl k).memLp_comp (stableLevyOriginalSmallTransform_memLp μ a ε hε n)).integrable (by norm_num)
  change (∫ ω,(stableLevyOriginalSmallTransform a ε n ∘ X k) ω-stableLevyOriginalSmallMean μ a ε n ∂P) = 0
  have he := (hl k).integral_comp (stableLevyOriginalSmallTransform_measurable a ε n).aestronglyMeasurable
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  change (∫ ω,(stableLevyOriginalSmallTransform a ε n ∘ X k) ω ∂P)-stableLevyOriginalSmallMean μ a ε n = 0
  rw [he]
  exact sub_self _

theorem stableLevyOriginalSmallIncrement_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    Var[stableLevyOriginalSmallIncrement X μ a ε n 0;P] ≤ ∫ x,(stableLevyOriginalSmallTransform a ε n x)^2 ∂μ := by
  have hf := (stableLevyOriginalSmallTransform_measurable a ε n).comp (hm 0)
  change Var[(fun ω => (stableLevyOriginalSmallTransform a ε n ∘ X 0) ω-stableLevyOriginalSmallMean μ a ε n);P] ≤ _
  rw [variance_sub_const hf.aestronglyMeasurable]
  have hb := variance_le_expectation_sq (μ := P) hf.aestronglyMeasurable
  simp only [Pi.pow_apply] at hb
  have he := (hl 0).integral_comp ((stableLevyOriginalSmallTransform_measurable a ε n).pow_const 2).aestronglyMeasurable
  exact hb.trans_eq he

theorem stableLevyOriginalSmallTransform_scaled_second (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (n : ℕ) (han : 0 < a n) (ε : ℝ) :
    (n : ℝ)*(∫ x,(stableLevyOriginalSmallTransform a ε n x)^2 ∂μ) = stableDomainScaledSmallSecondMoment μ a ε n := by
  simp only [stableLevyOriginalSmallTransform,stableDomainTruncate_div ε (a n) _ han,div_pow]
  rw [integral_div]
  unfold stableDomainScaledSmallSecondMoment stableDomainTruncatedSecondMoment
  ring

end ProSto.Basics
