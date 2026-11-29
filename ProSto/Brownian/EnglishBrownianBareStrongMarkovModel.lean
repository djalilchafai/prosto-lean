import ProSto.Brownian.EnglishBrownianBareStrongMarkovClock
import ProSto.Brownian.EnglishBrownianContinuityFixedTimeTransfer

/-! An actual adapted random-amplitude spike. At every deterministic time it
is an AE modification of the constructed source Wiener process. No stopping
law, independence failure or common null set is assumed. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

def englishBareStrongSpiked (t : ℝ≥0) (ω : EnglishBrownianSpikeSample) : Fin 1 → ℝ :=
  brownianSourceVectorModel 1 t ω +
    if t=englishBrownianSpikeClock ω then brownianSourceVectorModel 1 1 ω else 0

theorem englishBareStrongSpiked_fixed_time_ae (t : ℝ≥0) :
    englishBareStrongSpiked t =ᵐ[englishBrownianSpikeLaw] brownianSourceVectorModel 1 t := by
  filter_upwards [englishBrownianSpikeClock_ne_ae t] with ω hω
  simp [englishBareStrongSpiked,hω]

theorem englishBareStrongSpiked_adapted (t : ℝ≥0) :
    Measurable[englishBrownianSpikeFiltration t] (englishBareStrongSpiked t) := by
  by_cases ht : t<1
  · have he : englishBareStrongSpiked t = brownianSourceVectorModel 1 t := by
      funext ω
      have hn : t≠englishBrownianSpikeClock ω := ne_of_lt (ht.trans (englishBrownianSpikeClock_gt_one ω))
      simp [englishBareStrongSpiked,hn]
    rw [he]
    exact (brownian_source_vector_model 1).adapted t
  · have h1 : Measurable[englishBrownianSpikeFiltration t] (brownianSourceVectorModel 1 1) :=
      ((brownian_source_vector_model 1).adapted 1).mono
        (englishBrownianSpikeFiltration.mono (le_of_not_gt ht)) le_rfl
    have hm : Measurable[englishBrownianSpikeFiltration t]
        (fun ω => (1 : ℝ)+Real.exp (brownianSourceVectorModel 1 1 ω 0)) :=
      measurable_const.add (((measurable_pi_apply (0 : Fin 1)).comp h1).exp)
    have he : {ω | t=englishBrownianSpikeClock ω}=
        {ω | (t : ℝ)=(1 : ℝ)+Real.exp (brownianSourceVectorModel 1 1 ω 0)} := by
      ext ω
      exact Subtype.ext_iff
    have hs : MeasurableSet[englishBrownianSpikeFiltration t] {ω | t=englishBrownianSpikeClock ω} := by
      rw [he]
      exact measurableSet_eq_fun measurable_const hm
    exact ((brownian_source_vector_model 1).adapted t).add (h1.ite hs measurable_const)

theorem englishBareStrongSpiked_bare_filtered :
    IsEnglishFilteredBrownianBare 1 englishBrownianSpikeLaw englishBrownianSpikeFiltration
      englishBareStrongSpiked :=
  englishFilteredBrownian_bare_of_fixed_time_modification (brownian_source_vector_model 1)
    englishBareStrongSpiked_adapted englishBareStrongSpiked_fixed_time_ae

theorem englishBareStrongSpiked_fourier_martingale (freq : Fin 1 → ℝ) :
    Martingale (sourceBrownianFourierExponential englishBareStrongSpiked freq)
      englishBrownianSpikeFiltration englishBrownianSpikeLaw :=
  englishFilteredBrownian_fourier_of_fixed_time_modification (brownian_source_vector_model 1)
    englishBareStrongSpiked_adapted englishBareStrongSpiked_fixed_time_ae freq

theorem englishBareStrongSpiked_laplace_martingale (freq : Fin 1 → ℝ) :
    Martingale (sourceBrownianLaplaceExponential englishBareStrongSpiked freq)
      englishBrownianSpikeFiltration englishBrownianSpikeLaw :=
  englishFilteredBrownian_laplace_of_fixed_time_modification (brownian_source_vector_model 1)
    englishBareStrongSpiked_adapted englishBareStrongSpiked_fixed_time_ae freq

theorem englishBareStrongSpiked_conditional_fourier :
    sourceBrownianConditionalFourierCondition englishBrownianSpikeLaw englishBrownianSpikeFiltration
      englishBareStrongSpiked := by
  intro s t hst freq
  exact source_fourier_martingale_conditional englishBrownianSpikeLaw englishBrownianSpikeFiltration
    englishBareStrongSpiked englishBareStrongSpiked_adapted freq
    (englishBareStrongSpiked_fourier_martingale freq) s t hst.le

theorem englishBareStrongSpiked_at_clock (ω : EnglishBrownianSpikeSample) :
    englishBareStrongSpiked (englishBrownianSpikeClock ω) ω=
      brownianSourceVectorModel 1 (englishBrownianSpikeClock ω) ω+brownianSourceVectorModel 1 1 ω := by
  simp [englishBareStrongSpiked]

theorem englishBareStrongSpiked_after_clock (ω : EnglishBrownianSpikeSample) (u : ℝ≥0) (hu : 0<u) :
    englishBareStrongSpiked (englishBrownianSpikeClock ω+u) ω=
      brownianSourceVectorModel 1 (englishBrownianSpikeClock ω+u) ω := by
  have hn : englishBrownianSpikeClock ω+u≠englishBrownianSpikeClock ω :=
    ne_of_gt (lt_add_of_pos_right _ hu)
  simp [englishBareStrongSpiked,hn]

end ProSto.Brownian
