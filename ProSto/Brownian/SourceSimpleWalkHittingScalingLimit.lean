import ProSto.Brownian.DonskerFullSourceTheorem
import ProSto.Gaussian.RademacherSourceRemarks

/-! A simple symmetric random walk has Brownian motion as its space-time
scaling limit. The original iid signs supply the centering and unit variance. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Gaussian
open scoped Topology NNReal ENNReal

namespace ProSto.Brownian

theorem simple_walk_original_trajectory_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hl : ∀ n, HasLaw (X n) (rademacherSourceLaw 1) P) :
    IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) donskerWienerMeasure ∧
    Tendsto (donskerTrajectoryLaw P X hm 1) atTop (𝓝 donskerWienerMeasure.toProbabilityMeasure) := by
  have hv : Var[X 0;P] = 1 := by rw [(hl 0).variance_eq,rademacherSourceLaw_variance]; norm_num
  have hc : (∫ ω, X 0 ω ∂P) = 0 := (hl 0).integral_eq.trans (rademacherSourceLaw_mean 1)
  have dirac (x : ℝ) : Integrable (fun u : ℝ => u^2) ((1/2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hs : Integrable (fun u : ℝ => u^2) (rademacherSourceLaw 1) :=
    (dirac (-1)).add_measure (dirac 1)
  have h2 := (memLp_two_iff_integrable_sq (hm 0).aestronglyMeasurable).2
    ((hl 0).integrable_comp hs)
  have h := donsker_full_source_theorem P X hm hi (fun n => (hl n).identDistrib (hl 0)) h2 hc
    (by rw [hv]; norm_num)
  exact ⟨h.2.2.2.1, hv ▸ h.2.2.2.2.2.2.2⟩

end ProSto.Brownian
