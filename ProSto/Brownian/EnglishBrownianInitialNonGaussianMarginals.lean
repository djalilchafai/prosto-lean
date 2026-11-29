import ProSto.Brownian.EnglishBrownianInitialGaussianCounterexample
import ProSto.Gaussian.CramerGaussianIndependentSummands

/-! The non-Gaussian-start model has non-Gaussian marginals even at positive
times, not merely a non-Gaussian variable at the initial time. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem englishNonGaussianStart_marginal_notGaussian (t : ℝ≥0) :
    ¬ HasGaussianLaw (fun p => englishNonGaussianStart t p 0) englishNonGaussianStartLaw := by
  intro h
  let X : EnglishNonGaussianStartSpace → ℝ := Prod.fst
  let Y : EnglishNonGaussianStartSpace → ℝ :=
    fun p => sourceCenteredProcess (brownianSourceVectorModel 1) t p.2 0
  have hm : Measurable (fun ω => sourceCenteredProcess (brownianSourceVectorModel 1) t ω 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp
      ((brownianSourceVectorModel_measurable 1 t).sub (brownianSourceVectorModel_measurable 1 0))
  have hind : IndepFun X Y englishNonGaussianStartLaw :=
    indepFun_prod (X := id) (Y := fun ω => sourceCenteredProcess (brownianSourceVectorModel 1) t ω 0)
      measurable_id hm
  have hs : HasGaussianLaw (fun p => X p + Y p) englishNonGaussianStartLaw := by
    convert h using 1
    funext p
    simp only [X,Y,englishNonGaussianStart,Pi.add_apply]
    exact add_comm _ _
  have hg := (ProSto.Gaussian.cramerGaussian_independent_summands
    measurable_fst.aemeasurable (hm.comp measurable_snd).aemeasurable hind hs).1.isGaussian_map
  have hl : HasLaw X (ProSto.Gaussian.rademacherSourceLaw 1) englishNonGaussianStartLaw :=
    (show MeasurePreserving X englishNonGaussianStartLaw (ProSto.Gaussian.rademacherSourceLaw 1)
      from measurePreserving_fst).hasLaw
  rw [hl.map_eq] at hg
  exact ProSto.Gaussian.rademacherSourceLaw_not_gaussian 1 (by norm_num) hg
end ProSto.Brownian
