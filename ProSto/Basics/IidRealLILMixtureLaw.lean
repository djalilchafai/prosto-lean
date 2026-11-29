import ProSto.Basics.IidRealLILIntervalMixture
import ProSto.Basics.IidRealLILTwoPointKernel
import ProSto.Basics.IidRealLILMagnitudeDecomposition

/-! The endpoint kernel of the randomized intervals recovers the actual
centered law. This is a measure identity, not a postulated embedding law.+-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLILTwoPointKernel_mixture (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (m : ℝ≥0) (hm : 0 < m)
    (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hp : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν) = (m : ℝ))
    (hn : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILNegativeMagnitude ν) = (m : ℝ)) :
    (iidRealLILIntervalMixture ν m).bind iidRealLILTwoPointKernel = ν := by
  have hpi := (iidRealLILPositiveMagnitude_memLp ν hL2).integrable (by norm_num)
  have hni := (iidRealLILNegativeMagnitude_memLp ν hL2).integrable (by norm_num)
  have hpn : (∫⁻ a : ℝ≥0, ((a / m : ℝ≥0) : ℝ≥0∞)
      ∂iidRealLILPositiveMagnitude ν) = 1 := by
    have hh := (iidRealLILSizeBias_probability _ m hm hpi hp).measure_univ
    simpa only [iidRealLILSizeBias, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using hh
  have hnn : (∫⁻ a : ℝ≥0, ((a / m : ℝ≥0) : ℝ≥0∞)
      ∂iidRealLILNegativeMagnitude ν) = 1 := by
    have hh := (iidRealLILSizeBias_probability _ m hm hni hn).measure_univ
    simpa only [iidRealLILSizeBias, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using hh
  apply Measure.ext
  intro s hs
  change ((iidRealLILIntervalMixture ν m).bind
    (fun z : ℝ≥0 × ℝ≥0 => iidRealLILTwoPointLaw z.1 z.2)) s = ν s
  rw [Measure.bind_apply hs iidRealLILTwoPointLaw_measurable.aemeasurable,
    iidRealLILIntervalMixture_density, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac']
  · change ν {0} * iidRealLILTwoPointLaw 0 0 s + _ = ν s
    have hK : Measurable (fun z : ℝ≥0 × ℝ≥0 => iidRealLILTwoPointLaw z.1 z.2 s) :=
      (Measure.measurable_coe hs).comp iidRealLILTwoPointLaw_measurable
    rw [show iidRealLILTwoPointLaw 0 0 = Measure.dirac 0 by simp [iidRealLILTwoPointLaw],
      lintegral_withDensity_eq_lintegral_mul
        ((iidRealLILNegativeMagnitude ν).prod (iidRealLILPositiveMagnitude ν))
        (f := fun z => (((z.1 + z.2) / m : ℝ≥0) : ℝ≥0∞)) (by fun_prop) hK]
    simp only [Pi.mul_apply]
    have he (z : ℝ≥0 × ℝ≥0) :
        (((z.1 + z.2) / m : ℝ≥0) : ℝ≥0∞) * iidRealLILTwoPointLaw z.1 z.2 s =
          ((z.2 / m : ℝ≥0) : ℝ≥0∞) * Measure.dirac (-(z.1 : ℝ)) s +
            ((z.1 / m : ℝ≥0) : ℝ≥0∞) * Measure.dirac (z.2 : ℝ) s := by
      have hh := congrArg (fun μ : Measure ℝ => μ s)
        (iidRealLILTwoPointLaw_weight_cancel z.1 z.2 m)
      simpa only [Measure.smul_apply, Measure.add_apply, smul_eq_mul] using hh
    simp_rw [he]
    have hfneg : Measurable (fun a : ℝ≥0 => Measure.dirac (-(a : ℝ)) s) :=
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (by fun_prop))
    have hfpos : Measurable (fun a : ℝ≥0 => Measure.dirac (a : ℝ) s) :=
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (by fun_prop))
    have hf1 : Measurable (fun z : ℝ≥0 × ℝ≥0 =>
        ((z.2 / m : ℝ≥0) : ℝ≥0∞) * Measure.dirac (-(z.1 : ℝ)) s) :=
      (show Measurable (fun z : ℝ≥0 × ℝ≥0 =>
        ((z.2 / m : ℝ≥0) : ℝ≥0∞)) by fun_prop).mul (hfneg.comp measurable_fst)
    rw [lintegral_add_left hf1]
    have he1 : (∫⁻ z : ℝ≥0 × ℝ≥0,
        ((z.2 / m : ℝ≥0) : ℝ≥0∞) * Measure.dirac (-(z.1 : ℝ)) s
          ∂(iidRealLILNegativeMagnitude ν).prod (iidRealLILPositiveMagnitude ν)) =
        ((iidRealLILNegativeMagnitude ν).map (fun a : ℝ≥0 => -(a : ℝ))) s := by
      simp_rw [mul_comm _ (Measure.dirac _ s)]
      rw [lintegral_prod_mul (f := fun a : ℝ≥0 => Measure.dirac (-(a : ℝ)) s)
        (g := fun a : ℝ≥0 => ((a / m : ℝ≥0) : ℝ≥0∞))
        hfneg.aemeasurable (by fun_prop), hpn, mul_one,
        Measure.map_apply (by fun_prop) hs]
      simp only [Measure.dirac_apply' _ hs]
      simpa only [Pi.one_def, one_mul] using
        (lintegral_indicator_const_comp (μ := iidRealLILNegativeMagnitude ν)
          (f := fun a : ℝ≥0 => -(a : ℝ)) (by fun_prop) hs 1)
    have he2 : (∫⁻ z : ℝ≥0 × ℝ≥0,
        ((z.1 / m : ℝ≥0) : ℝ≥0∞) * Measure.dirac (z.2 : ℝ) s
          ∂(iidRealLILNegativeMagnitude ν).prod (iidRealLILPositiveMagnitude ν)) =
        ((iidRealLILPositiveMagnitude ν).map (fun a : ℝ≥0 => (a : ℝ))) s := by
      rw [lintegral_prod_mul (f := fun a : ℝ≥0 => ((a / m : ℝ≥0) : ℝ≥0∞))
        (g := fun a : ℝ≥0 => Measure.dirac (a : ℝ) s)
        (by fun_prop) hfpos.aemeasurable, hnn, one_mul,
        Measure.map_apply (by fun_prop) hs]
      simp only [Measure.dirac_apply' _ hs]
      simpa only [Pi.one_def, one_mul] using
        (lintegral_indicator_const_comp (μ := iidRealLILPositiveMagnitude ν)
          (f := fun a : ℝ≥0 => (a : ℝ)) (by fun_prop) hs 1)
    rw [he1, he2]
    have hh := congrArg (fun μ : Measure ℝ => μ s) (iidRealLIL_magnitude_decomposition ν)
    simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_assoc] using hh
  · exact (Measure.measurable_coe hs).comp iidRealLILTwoPointLaw_measurable

theorem iidRealLIL_centered_interval_kernel_representation (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    IsProbabilityMeasure G ∧ G.bind iidRealLILTwoPointKernel = ν ∧
      Integrable (fun z : ℝ≥0 × ℝ≥0 => (z.1 : ℝ) * z.2) G ∧
      (∫ z : ℝ≥0 × ℝ≥0, (z.1 : ℝ) * z.2 ∂G) = Var[id; ν] := by
  have hh := iidRealLILIntervalMixture_centered_construction ν hL2 hc hv
  have hp0 := iidRealLIL_positive_magnitude_mean_pos ν hL2 hc hv
  have hp : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν) =
      (iidRealLILCommonMagnitudeMean ν : ℝ) :=
    (Real.coe_toNNReal _ hp0.le).symm
  have hn : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILNegativeMagnitude ν) =
      (iidRealLILCommonMagnitudeMean ν : ℝ) := by
    rw [← iidRealLIL_signed_means_equal ν (hL2.integrable (by norm_num)) hc]
    exact hp
  exact ⟨hh.2.1, iidRealLILTwoPointKernel_mixture ν _ hh.1 hL2 hp hn,
    hh.2.2.1, hh.2.2.2⟩

end ProSto.Basics
