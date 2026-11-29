import ProSto.Brownian.EnglishHittingNegativeLevelBoundary
import ProSto.Brownian.EnglishHittingSourceCompanions
import ProSto.Brownian.SourceFirstHitReflectionRoute
import ProSto.Brownian.HittingLawRemarksChiSquare

/-! English D19. At negative levels the upper-supremum calculation fails.
Reflect the path first; at level zero the hitting law is atomic. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem english_inverse_square_negative_sup_counterexample :
    let P := EnglishNegativeHit.P
    let B := EnglishNegativeHit.B
    IsEnglishSourceBrownian 1 P (sourceWienerEvaluation 1) ∧
    ∃ t : ℝ≥0, 0<t ∧ P {ω | brownianLevelHittingTime B (-1) ω ≤ t} < 1 ∧
      P {ω | (-1:ℝ) ≤ pathSupremum (B:=B) t ω} = 1 ∧ P {ω | (-1:ℝ) ≤ |B t ω|} = 1 := by
  obtain ⟨t,ht,hp,hs⟩ := EnglishNegativeHit.negative_level_sup_probability_counterexample
  let B := EnglishNegativeHit.B
  have he : sourceRationalPathSup B t = pathSupremum (B:=B) t :=
    funext fun ω => sourceRationalPathSup_eq B t ω ((continuous_apply 0).comp ω.continuous)
  rw [he] at hs
  refine ⟨EnglishNegativeHit.actual_source_isFrench.toIsEnglishSourceBrownian,t,ht,hp,hs,?_⟩
  rw [show {ω | (-1:ℝ) ≤ |B t ω|} = univ from eq_univ_of_forall (fun ω => by
    exact (by norm_num : (-1:ℝ) ≤ 0).trans (abs_nonneg _))]
  exact measure_univ

theorem english_inverse_square_signed_correction {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    (∀ a t, 0 ≤ a → P {ω | brownianLevelHittingReal B a ω ≤ (t:ℝ≥0)} =
      P {ω | a ≤ |B t ω|}) ∧
    (∀ a, a < 0 → IsBrownianReal (fun t ω => -B t ω) P ∧
      ∀ ω, brownianLevelHittingTime B a ω = brownianLevelHittingTime (fun t ω => -B t ω) (-a) ω) ∧
    (∀ a : ℝ, P.map (brownianLevelHittingReal B a) = P.map (fun ω => a^2/(B 1 ω)^2)) ∧
    P.map (brownianLevelHittingReal B 0) = Measure.dirac (0:ℝ) := by
  let := hc.ambient_isComplete
  exact ⟨fun a t ha => bmdens_hitting_cdf_reflection P B hB hm a ha t,
    fun a _ => ⟨hB.neg,fun ω => (hitting_negation_symmetry B a ω).symm⟩,
    bmdens_inverse_square_law P F hc B hB hm,brownian_actual_hitting_zero_law P B hB⟩
end ProSto.Brownian
