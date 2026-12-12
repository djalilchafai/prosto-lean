import ProSto.Basics.StableDomainOfAttractionContinuousCentering
import ProSto.Basics.StableDomainOfAttractionOriginalSums

/-! Actual finite iid sums and their continuous canonical compensation
on the arbitrary original probability space. Index zero is exactly zero. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

def stableDomainContinuousNormalizedSum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X k ω)/a n-(n : ℝ)*stableDomainContinuousCenteringMean μ a n

theorem stableDomainContinuousNormalizedSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) : Measurable (stableDomainContinuousNormalizedSum X μ a n) :=
  ((Finset.measurable_sum _ (fun k _ => hm k)).div_const _).sub_const _

theorem stableDomainContinuousNormalizedSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ω : Ω) : stableDomainContinuousNormalizedSum X μ a 0 ω = 0 := by
  simp [stableDomainContinuousNormalizedSum]

theorem stableDomainContinuousNormalizedSum_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    charFun (P.map (stableDomainContinuousNormalizedSum X μ a n)) t =
      (Complex.exp (-((t*stableDomainContinuousCenteringMean μ a n : ℝ) : ℂ)*Complex.I)*
        charFun μ (t/a n))^n := by
  let S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, X k ω
  let b := -(n : ℝ)*stableDomainContinuousCenteringMean μ a n
  have hS : Measurable S := Finset.measurable_sum _ (fun k _ => hm k)
  have hmap : P.map (stableDomainContinuousNormalizedSum X μ a n) =
      ((P.map S).map (fun x : ℝ => (a n)⁻¹*x)).map (fun x : ℝ => x+b) := by
    rw [Measure.map_map (g := fun x : ℝ => x+b) (f := fun x : ℝ => (a n)⁻¹*x)
      (by fun_prop) (by fun_prop)]
    rw [Measure.map_map (g := (fun x : ℝ => x+b) ∘ (fun x : ℝ => (a n)⁻¹*x))
      (f := S) (by fun_prop) hS]
    congr 1
    funext ω
    dsimp [stableDomainContinuousNormalizedSum,S,b]
    ring
  rw [hmap,charFun_map_add_const,charFun_map_mul,
    stableDomain_original_iid_sum_characteristic P X μ hi hl,mul_pow,← Complex.exp_natCast_mul]
  have he : (a n)⁻¹*t = t/a n := by ring
  rw [he,mul_comm]
  congr 1
  congr 1
  simp only [Real.inner_apply,starRingEnd_apply,star_trivial]
  dsimp [b]
  push_cast
  ring

end ProSto.Basics
