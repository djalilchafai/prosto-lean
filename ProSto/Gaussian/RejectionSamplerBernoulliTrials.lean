import ProSto.Gaussian.RejectionSamplerGeometricTermination

/-! The coin-toss connection is an actual iid Bernoulli law derived from
the iid proposal/uniform rows and their actual acceptance set. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

def rejectionSamplerCoin {α : Type*} (A : Set α) : α → ℝ :=
  A.indicator (fun _ => 1)

theorem rejectionSampler_coin_measurable {α : Type*} [MeasurableSpace α]
    (A : Set α) (hA : MeasurableSet A) : Measurable (rejectionSamplerCoin A) :=
  measurable_const.indicator hA

theorem rejectionSampler_coin_hasLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A) :
    HasLaw (rejectionSamplerCoin A)
      (bernoulliMeasure (1:ℝ) 0 (rejectionSamplerSuccessParameter μ A)) μ :=
  hasLaw_indicator_bernoulliMeasure (1:ℝ) hA.nullMeasurableSet

theorem rejectionSampler_coins_independent {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A) :
    iIndepFun (fun n (ω : ℕ → α) => rejectionSamplerCoin A (ω n)) (rejectionSamplerIidLaw μ) :=
  iIndepFun_infinitePi (X := fun _ : ℕ => rejectionSamplerCoin A)
    (fun _ => rejectionSampler_coin_measurable A hA)

theorem rejectionSampler_coin_coordinate_hasLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A) (n : ℕ) :
    HasLaw (fun ω : ℕ → α => rejectionSamplerCoin A (ω n))
      (bernoulliMeasure (1:ℝ) 0 (rejectionSamplerSuccessParameter μ A))
      (rejectionSamplerIidLaw μ) :=
  (rejectionSampler_coin_hasLaw μ A hA).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).hasLaw

end ProSto.Gaussian
