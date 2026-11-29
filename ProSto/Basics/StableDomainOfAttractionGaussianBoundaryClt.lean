import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryCharacteristicLimit
import ProSto.Basics.StableDomainOfAttractionOriginalSums
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! Genuine Gaussian attraction of a centered infinite-second-moment
primitive law, for iid variables on the arbitrary original probability
space. This is the boundary counterexample component, not the general
non-Gaussian stable CLT or a functional process limit. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

def stableDomainGaussianBoundaryRawSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X k ω)/stableDomainGaussianBoundaryScale n

theorem stableDomainGaussianBoundaryRawSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (stableDomainGaussianBoundaryRawSum X n) :=
  (Finset.measurable_sum _ (fun k _ => hm k)).div_const _

theorem stableDomainGaussianBoundaryRawSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    stableDomainGaussianBoundaryRawSum X 0 ω = 0 := by simp [stableDomainGaussianBoundaryRawSum]

theorem stableDomainGaussianBoundaryRawSum_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hl : ∀ k, HasLaw (X k) stableDomainGaussianBoundaryLaw P) (n : ℕ) (t : ℝ) :
    charFun (P.map (stableDomainGaussianBoundaryRawSum X n)) t =
      (charFun stableDomainGaussianBoundaryLaw (t/stableDomainGaussianBoundaryScale n))^n := by
  let S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, X k ω
  have hS : Measurable S := Finset.measurable_sum _ (fun k _ => hm k)
  have he : stableDomainGaussianBoundaryRawSum X n = fun ω =>
      (stableDomainGaussianBoundaryScale n)⁻¹*S ω := by
    funext ω
    dsimp [stableDomainGaussianBoundaryRawSum,S]
    ring
  rw [he,charFun_map_mul_comp hS.aemeasurable,
    stableDomain_original_iid_sum_characteristic P X stableDomainGaussianBoundaryLaw hi hl]
  congr 2
  ring

theorem stableDomainGaussianBoundary_original_iid_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hl : ∀ k, HasLaw (X k) stableDomainGaussianBoundaryLaw P) :
    TendstoInDistribution (stableDomainGaussianBoundaryRawSum X) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (stableDomainGaussianBoundaryRawSum_measurable X hm n).aemeasurable
  · exact measurable_id.aemeasurable
  · intro t
    simp_rw [stableDomainGaussianBoundaryRawSum_characteristic P X hm hi hl]
    rw [Measure.map_id,charFun_gaussianReal]
    simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,
      Complex.ofReal_zero,Complex.ofReal_one,NNReal.coe_one,mul_zero,zero_mul,add_zero,zero_add,one_mul,zero_sub]
      using stableDomainGaussianBoundaryLaw_characteristic_power_limit t

end ProSto.Basics
