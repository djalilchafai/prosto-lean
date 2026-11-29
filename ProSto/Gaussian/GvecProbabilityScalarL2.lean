import ProSto.Gaussian.GvecProbabilityMeanBound

/-! Probability-only Gaussian convergence: bounded actual parameters yield
uniform fourth moments; source power-UI and cvdui yield actual L² convergence
and L² membership of the limit, neither assumed. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

theorem gvecProbability_scalar_L2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (y : Ω → ℝ)
    (hYm : ∀ n, Measurable (Y n)) (hY : ∀ n, HasGaussianLaw (Y n) P)
    (hy : Measurable y) (hc : TendstoInMeasure P Y atTop y) :
    MemLp y 2 P ∧ Tendsto (fun n => eLpNorm (Y n-y) 2 P) atTop (𝓝 0) := by
  obtain ⟨B, hBt, hB⟩ := gvec_scalar_uniform_Lp_bound Y hY
    (gvecProbability_mean_bounded Y y hY hy hc)
    (gvecProbability_variance_bounded Y y hY hy hc) 4 (by norm_num) (by norm_num)
  have hm := gvec_moment_sup_of_norm_bound Y hYm 4 (by norm_num) B hBt
    (by simpa using hB)
  have hui := (ProSto.Martingales.lpSource_subcritical_power_UI Y hYm 4 2
    (by norm_num) (by norm_num) hm).2.2.2
  have hpow (n : ℕ) : Measurable (fun ω => ‖Y n ω‖₊^(2 : ℝ)) :=
    (NNReal.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp (hYm n).nnnorm
  have huac := (ProSto.Basics.uniformAbsoluteContinuity_iff_source_tails P _ hpow).mpr hui
  have hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε ≤ |Y n ω-y ω|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp hc
  have h := (ProSto.Basics.cvdui_source_Lp P Y hYm y hy 2 (by norm_num)
    (fun n => by simpa using (hY n).memLp_two)).mpr ⟨hprob, huac⟩
  simpa using h

end ProSto.Gaussian
