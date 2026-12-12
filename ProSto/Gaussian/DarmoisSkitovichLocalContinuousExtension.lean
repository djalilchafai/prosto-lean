import ProSto.Gaussian.DarmoisSkitovichLogModulusRegularity
import Mathlib.Topology.TietzeExtension

/-! A genuinely locally continuous real function has a continuous extension
of its germ, and the actual characteristic logarithmic modulus is locally
continuous without any moment premise. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_continuous_germ_extension (f : ℝ → ℝ)
    (hf : ∀ᶠ x in 𝓝 (0 : ℝ), ContinuousAt f x) :
    ∃ g : C(ℝ,ℝ), (g : ℝ → ℝ) =ᶠ[𝓝 0] f := by
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hf
  have hr : 0 < R/2 := by linarith
  have hcont : ContinuousOn f (Metric.closedBall 0 (R/2)) := by
    intro x hx
    have hx' : |x| ≤ R/2 := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hx
    have hxR : |x| < R := hx'.trans_lt (by linarith)
    exact (hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hxR)).continuousWithinAt
  let fc : C(Metric.closedBall (0:ℝ) (R/2),ℝ) :=
    ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  obtain ⟨g,hg⟩ := fc.exists_restrict_eq Metric.isClosed_closedBall
  refine ⟨g,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with x hx
  have hx' : x ∈ Metric.closedBall (0:ℝ) (R/2) := Metric.ball_subset_closedBall hx
  exact congrArg (fun q : C(Metric.closedBall (0:ℝ) (R/2),ℝ) => q ⟨x,hx'⟩) hg

theorem darmoisSkitovichLogModulus_locally_continuous
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᶠ x in 𝓝 (0 : ℝ), ContinuousAt (darmoisSkitovichLogModulus μ) x := by
  filter_upwards [darmoisSkitovich_charFun_eventually_ne_zero μ] with x hx
  exact continuous_charFun.continuousAt.norm.log (norm_ne_zero_iff.mpr hx)

end ProSto.Gaussian
