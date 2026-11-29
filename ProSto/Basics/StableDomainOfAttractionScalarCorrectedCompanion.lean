import ProSto.Basics.StableDomainOfAttractionOriginalSpaceClt
import ProSto.Basics.StableDomainOfAttractionInfiniteSecondMoment
import ProSto.Basics.StableDomainOfAttractionAsymmetricParetoModel
import ProSto.Basics.StableLevyStableLaw
import ProSto.Basics.StableLevyNonGaussianLaw

/-! Corrected scalar companion to `ch-brownien.tex:194–197`. Explicit
standard original-law regular-variation and asymmetric tail-balance
hypotheses replace any unqualified infinite-variance implication. The
normalization, centering, non-Gaussian limit law and its alpha-stability
are derived. This endpoint deliberately makes no finite-dimensional or
trajectory-process convergence claim; the Lévy functional limit remains
a separate active obligation. The Gaussian-boundary counterexample is
independently accepted in its own immutable packet. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_scalar_corrected_companion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    let a := stableDomainIntegerNormalization μ
    let ν : Measure ℝ := stableLevyContinuousExponentLaw α p h.alpha_pos h.alpha_lt_two
      h.balance_nonneg h.balance_le_one
    ((∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂μ) = ⊤) ∧
    StableDomainOfAttractionNormalization μ a ∧
    (∀ ω : Ω, stableDomainContinuousNormalizedSum X μ a 0 ω = 0) ∧
    TendstoInDistribution (stableDomainContinuousNormalizedSum X μ a) atTop id (fun _ => P) ν ∧
    (∀ m : ℝ, ∀ v : ℝ≥0, ν ≠ gaussianReal m v) ∧
    (∀ A B : ℝ, 0 < A → 0 < B →
      (ν.prod ν).map (fun z => A*z.1+B*z.2) =
        ν.map (fun z => stableLevyStableScale α A B*z+stableLevyStableShift α p A B)) := by
  refine ⟨stableDomain_infinite_second_moment μ h,stableDomain_normalization_from_tails μ h,
    stableDomainContinuousNormalizedSum_zero X μ (stableDomainIntegerNormalization μ),
    stableDomain_original_space_canonical_exponent_clt P X hm μ hi hl h,?_,?_⟩
  · exact stableLevyContinuousExponentLaw_not_gaussian α p h.alpha_pos h.alpha_lt_two
      h.balance_nonneg h.balance_le_one
  · intro A B hA hB
    exact stableLevy_weighted_product_law α p A B h.alpha_pos h.alpha_lt_two
      h.balance_nonneg h.balance_le_one hA hB

theorem stableDomain_asymmetric_original_laws_nonvacuous (α : ℝ) (hα : 0 < α) (hα2 : α < 2)
    (p q : ℝ≥0) (hpq : p+q=1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ StableDomainOfAttractionTails μ α (p : ℝ) :=
  ⟨stableDomainAsymmetricParetoLaw α p q,stableDomainAsymmetricParetoLaw_probability α hα p q hpq,
    stableDomain_asymmetric_pareto_tail_hypotheses α hα hα2 p q hpq⟩

end ProSto.Basics
