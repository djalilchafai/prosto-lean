import ProSto.Brownian.BrownianSourceJuxtaposition
import ProSto.Brownian.BrownianIncrementAbsoluteMoments
import ProSto.Brownian.KolmogorovFullSourceTheorem

/-! Source `bm` existence stage (1624–1638): apply kolcon at p=4, epsilon=1
to the actual independent-unit-block juxtaposition, then transfer its derived
Gaussian laws to the constructed continuous modification. No target Brownian
model, basis, or modification is a premise. The final all-dimensional and
critical-exponent assertions are separate continuation goals. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem brownianSourceJuxtaposition_fourth_moment_bound (s t : ℝ≥0) :
    Integrable (fun ω => ‖brownianSourceJuxtaposition s ω-brownianSourceJuxtaposition t ω‖^(4 : ℝ))
      preBrownianNormalProduct ∧
      (∫ ω, ‖brownianSourceJuxtaposition s ω-brownianSourceJuxtaposition t ω‖^(4 : ℝ) ∂preBrownianNormalProduct) ≤
        (brownianStandardAbsMoment 4+1) * |(s : ℝ)-(t : ℝ)| ^ (1+(1 : ℝ)) := by
  obtain ⟨hint, heq⟩ := preBrownian_increment_absolute_moment brownianSourceJuxtaposition_preBrownian
    4 (by norm_num) s t
  refine ⟨hint, ?_⟩
  rw [heq]
  norm_num only [show (4 : ℝ)/2 = 2 by norm_num, show (1 : ℝ)+1 = 2 by norm_num]
  gcongr
  linarith

/-- An actual positive-dimensional Brownian model on a constructed probability
space, obtained in the source's Hilbert-series, juxtaposition, kolcon order. -/
theorem brownian_source_scalar_model_exists :
    ∃ B : ℝ≥0 → PreBrownianNormalSample → ℝ,
      (∀ t, Measurable (B t)) ∧ IsBrownianReal B preBrownianNormalProduct ∧
      SourceKolmogorovModification preBrownianNormalProduct brownianSourceJuxtaposition B 4 1 := by
  have hc : 0 < brownianStandardAbsMoment 4+1 := by
    linarith [brownianStandardAbsMoment_nonneg 4]
  obtain ⟨B, hB⟩ := kolcon_full_source_theorem preBrownianNormalProduct brownianSourceJuxtaposition
    4 1 (brownianStandardAbsMoment 4+1) (by norm_num) (by norm_num) hc
    brownianSourceJuxtaposition_measurable brownianSourceJuxtaposition_fourth_moment_bound
  have hpre : IsPreBrownianReal B preBrownianNormalProduct :=
    brownianSourceJuxtaposition_preBrownian.congr (fun t => (hB.ae_eq t).symm)
  exact ⟨B, hB.measurable,
    {toIsPreBrownianReal := hpre, cont := Filter.Eventually.of_forall hB.continuous}, hB⟩

/-- The actual constructed scalar Brownian process. -/
def brownianSourceScalarModel : ℝ≥0 → PreBrownianNormalSample → ℝ :=
  brownian_source_scalar_model_exists.choose

theorem brownianSourceScalarModel_measurable (t : ℝ≥0) : Measurable (brownianSourceScalarModel t) :=
  brownian_source_scalar_model_exists.choose_spec.1 t

theorem brownianSourceScalarModel_isBrownian :
    IsBrownianReal brownianSourceScalarModel preBrownianNormalProduct :=
  brownian_source_scalar_model_exists.choose_spec.2.1

theorem brownianSourceScalarModel_modification :
    SourceKolmogorovModification preBrownianNormalProduct brownianSourceJuxtaposition brownianSourceScalarModel 4 1 :=
  brownian_source_scalar_model_exists.choose_spec.2.2

/-- Nondegeneracy is an actual law of the constructed model. -/
theorem brownianSourceScalarModel_time_one_law :
    HasLaw (brownianSourceScalarModel 1) (gaussianReal 0 1) preBrownianNormalProduct :=
  brownianSourceScalarModel_isBrownian.toIsPreBrownianReal.hasLaw_eval 1

end ProSto.Brownian
