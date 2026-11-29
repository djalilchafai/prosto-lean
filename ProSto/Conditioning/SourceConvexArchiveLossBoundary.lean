import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! A genuine L2 probability counterexample to the READING that replacing
mean-square loss by every convex loss preserves the mean as minimizer.
The archive663–664 is ambiguous; this does not label its intended Jensen-gap
reading false or edit the source. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Conditioning

def sourceConvexArchiveBias : unitInterval := ⟨3/4,by constructor <;> norm_num⟩
def sourceConvexArchiveLossProbability : Measure (Fin 2) :=
  bernoulliMeasure 0 1 sourceConvexArchiveBias
instance : IsProbabilityMeasure sourceConvexArchiveLossProbability := by
  unfold sourceConvexArchiveLossProbability
  infer_instance
def sourceConvexArchiveLossInput (i : Fin 2) : ℝ := if i=0 then 0 else 4
def sourceConvexArchiveAbsoluteLoss (c : ℝ) : ℝ :=
  ∫ i, |sourceConvexArchiveLossInput i-c| ∂sourceConvexArchiveLossProbability

theorem sourceConvexArchive_loss_input_L2 :
    MemLp sourceConvexArchiveLossInput 2 sourceConvexArchiveLossProbability :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun i => by fin_cases i <;> norm_num [sourceConvexArchiveLossInput])

theorem sourceConvexArchive_absolute_convex : ConvexOn ℝ univ (fun x : ℝ => |x|) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  simpa only [smul_eq_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

theorem sourceConvexArchive_loss_input_mean :
    (∫ i, sourceConvexArchiveLossInput i ∂sourceConvexArchiveLossProbability)=1 := by
  rw [sourceConvexArchiveLossProbability,integral_bernoulliMeasure]
  norm_num [sourceConvexArchiveBias,sourceConvexArchiveLossInput]

theorem sourceConvexArchive_absolute_loss_zero : sourceConvexArchiveAbsoluteLoss 0=1 := by
  unfold sourceConvexArchiveAbsoluteLoss
  rw [sourceConvexArchiveLossProbability,integral_bernoulliMeasure]
  norm_num [sourceConvexArchiveBias,sourceConvexArchiveLossInput]

theorem sourceConvexArchive_absolute_loss_mean :
    sourceConvexArchiveAbsoluteLoss
      (∫ i, sourceConvexArchiveLossInput i ∂sourceConvexArchiveLossProbability)=3/2 := by
  rw [sourceConvexArchive_loss_input_mean]
  unfold sourceConvexArchiveAbsoluteLoss
  rw [sourceConvexArchiveLossProbability,integral_bernoulliMeasure]
  norm_num [sourceConvexArchiveBias,sourceConvexArchiveLossInput]

theorem sourceConvexArchive_mean_not_absolute_loss_minimizer :
    ¬ ∀ c : ℝ, sourceConvexArchiveAbsoluteLoss
      (∫ i, sourceConvexArchiveLossInput i ∂sourceConvexArchiveLossProbability) ≤
        sourceConvexArchiveAbsoluteLoss c := by
  intro h
  have hh := h 0
  rw [sourceConvexArchive_absolute_loss_mean,sourceConvexArchive_absolute_loss_zero] at hh
  norm_num at hh

end ProSto.Conditioning
