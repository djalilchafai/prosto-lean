import ProSto.Basics.StableDomainOfAttractionTruncatedCentering
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Actual normalized sums on the arbitrary original probability space,
with the canonical truncated centering. The finite characteristic product
is derived from iid inputs. No asymptotic characteristic contract is
assumed here, and no scalar or path limit is yet claimed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

def stableDomainNormalizedSum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((∑ k ∈ Finset.range n, X k ω)-stableDomainCentering μ a n)/a n

theorem stableDomainNormalizedSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) : Measurable (stableDomainNormalizedSum X μ a n) :=
  ((Finset.measurable_sum _ (fun k _ => hm k)).sub_const _).div_const _

theorem stableDomainNormalizedSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ω : Ω) : stableDomainNormalizedSum X μ a 0 ω = 0 := by
  simp [stableDomainNormalizedSum,stableDomainCentering]

theorem stableDomain_original_iid_sum_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ k ∈ Finset.range n, X k ω)) t = (charFun μ t)^n := by
  rw [(hi.restrict _).charFun_map_fun_finsetSum_eq_prod (fun k _ => (hl k).aemeasurable)]
  simp only [(hl _).map_eq,Finset.prod_const,Finset.card_range,Pi.pow_apply]

theorem stableDomainNormalizedSum_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    charFun (P.map (stableDomainNormalizedSum X μ a n)) t =
      (charFun μ (t/a n))^n *
        Complex.exp ((↑((-stableDomainCentering μ a n/a n)*t) : ℂ)*Complex.I) := by
  let S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, X k ω
  have hS : Measurable S := Finset.measurable_sum _ (fun k _ => hm k)
  have hmap : P.map (stableDomainNormalizedSum X μ a n) =
      ((P.map S).map (fun x : ℝ => (a n)⁻¹*x)).map
        (fun x : ℝ => x+(-stableDomainCentering μ a n/a n)) := by
    rw [Measure.map_map (g := fun x : ℝ => x+(-stableDomainCentering μ a n/a n))
      (f := fun x : ℝ => (a n)⁻¹*x) (by fun_prop) (by fun_prop)]
    rw [Measure.map_map (g := (fun x : ℝ => x+(-stableDomainCentering μ a n/a n)) ∘
      (fun x : ℝ => (a n)⁻¹*x)) (f := S) (by fun_prop) hS]
    congr 1
    funext ω
    dsimp [stableDomainNormalizedSum,S]
    ring
  rw [hmap,charFun_map_add_const,charFun_map_mul]
  simp only [Real.inner_apply]
  rw [stableDomain_original_iid_sum_characteristic P X μ hi hl]
  congr 2
  ring

end ProSto.Basics
