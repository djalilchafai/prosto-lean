import ProSto.Basics.StableLevyJumpSecondMoment
import ProSto.Basics.StableDomainOfAttractionTruncatedSecondMomentReal

/-! Actual closed-cutoff second moments of the candidate Lévy measure.
Boundary nullity and integrability are derived from its density. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_truncated_second_moment (α p R : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : 0 < R) :
    Integrable (fun x => (stableDomainTruncate R x)^2) (stableLevyJumpMeasure α p) ∧
      stableDomainTruncatedSecondMoment (stableLevyJumpMeasure α p) R =
        (α/(2-α))*R^(2-α) := by
  let ν := stableLevyJumpMeasure α p
  letI : NullSingletonClass ν := ⟨fun x => stableLevyJumpMeasure_singleton α p x⟩
  have he : (fun x => ENNReal.ofReal ((stableDomainTruncate R x)^2)) =
      (Icc (-R) R).indicator (fun x : ℝ => ENNReal.ofReal (x^2)) := by
    funext x
    simp only [stableDomainTruncate,Set.indicator_apply,mem_Icc,← abs_le]
    split_ifs <;> simp
  have hM : (∫⁻ x, ENNReal.ofReal ((stableDomainTruncate R x)^2) ∂ν) =
      ENNReal.ofReal ((α/(2-α))*R^(2-α)) := by
    rw [he,lintegral_indicator measurableSet_Icc,
      setLIntegral_congr (Ioo_ae_eq_Icc (a := -R) (b := R) (μ := ν)).symm]
    exact stableLevyJumpMeasure_small_second_moment α p R hα hα2 hp0 hp1 hR
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ (stableDomainTruncate R x)^2 := Eventually.of_forall (fun _ => sq_nonneg _)
  have hi : Integrable (fun x => (stableDomainTruncate R x)^2) ν := by
    refine ⟨((stableDomainTruncate_measurable R).pow_const 2).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal hnonneg).mpr
    rw [hM]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg] at hM
  have hh := congrArg ENNReal.toReal hM
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

end ProSto.Basics
