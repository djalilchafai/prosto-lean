import ProSto.Brownian.SourceLevyMarkovInclusion

/-! Starting-law qualifications for the Brownian process-class diagram. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem source_brownian_gaussian_iff_initial (hB : IsFrenchSourceBrownian d P B) :
    IsGaussianProcess B P ↔ HasGaussianLaw (B 0) P :=
  ⟨fun hg => hg.hasGaussianLaw_eval 0,hB.isGaussianProcess_of_gaussian_initial⟩

theorem source_brownian_martingale_iff_initial_integrable (hB : IsFrenchSourceBrownian d P B) :
    Martingale B (Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable)) P
      ↔ Integrable (B 0) P := by
  let F := Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable)
  refine ⟨fun h => h.integrable 0,fun h0 => ⟨Filtration.stronglyAdapted_natural _,?_⟩⟩
  intro s t hst
  have hdiff := (hB.toIsEnglishSourceBrownian.center_isGaussianProcess.hasGaussianLaw_eval t).integrable
  have hBt : Integrable (B t) P := by
    convert hdiff.add h0 using 1
    ext ω j
    change B t ω j = B t ω j-B 0 ω j+B 0 ω j
    abel
  have hcoord (j : Fin d) : ∀ᵐ ω ∂P, P[B t | F s] ω j = B s ω j := by
    let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact (L.comp_condExp_comm (m := F s) hBt).trans
      ((hB.natural_fromStart.coordinate_martingale j (L.integrable_comp h0)).condExp_ae_eq hst)
  exact (ae_all_iff.mpr hcoord).mono (fun _ h => funext h)

end ProSto.Brownian
