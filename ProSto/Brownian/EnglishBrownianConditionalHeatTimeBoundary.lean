import ProSto.Brownian.EnglishBrownianConditionalHeatCounterexample

/-! A specific bounded Borel test has no time-continuous conditional version
at time1 in the actual weak-English countermodel. This is a one-test
obstruction, not a claim that every scalar test fails a heat equation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishHeatApproachOne (n : ℕ) : ℝ≥0 := 1 + 1 / ((n : ℝ≥0)+1)

theorem englishHeatApproachOne_gt (n : ℕ) : 1 < englishHeatApproachOne n := by
  unfold englishHeatApproachOne
  have : (0 : ℝ≥0) < 1/((n : ℝ≥0)+1) := by positivity
  exact lt_add_of_pos_right 1 this

theorem englishHeatApproachOne_tendsto : Tendsto englishHeatApproachOne atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (1 : ℝ≥0)+1/((n : ℝ≥0)+1)) atTop (𝓝 1)
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ≥0))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

theorem englishBrownianAnticipative_singleton_zero_ae (t : ℝ≥0) (ht : 1<t) :
    (fun ω => englishHeatSingletonTest (englishBrownianAnticipative 1 t ω))
      =ᵐ[brownianSourceVectorProbability 1] fun _ => (0 : ℝ) := by
  have hl := (englishBrownian_actual_vector_model 1).increment_law 1 t ht.le
  have : NullSingletonClass (gaussianReal 0 (t-1)) :=
    nullSingletonClass_gaussianReal (ne_of_gt (tsub_pos_iff_lt.mpr ht))
  have he : ∀ᵐ z : Fin 1 → ℝ ∂sourceBrownianGaussian 1 (t-1), z ≠ 0 := by
    unfold sourceBrownianGaussian
    exact ae_iff.mpr (by simp)
  have hz : ∀ᵐ z ∂sourceBrownianGaussian 1 (t-1), englishHeatSingletonTest z=0 := by
    filter_upwards [he] with z hz
    simp [englishHeatSingletonTest,hz]
  exact (hl.ae_iff (englishHeatSingletonTest_measurable.eq measurable_const)).mpr hz

theorem englishBrownianAnticipative_conditional_singleton_zero_ae (t : ℝ≥0) (ht : 1<t) :
    (brownianSourceVectorProbability 1)[(fun ω =>
      englishHeatSingletonTest (englishBrownianAnticipative 1 t ω)) |
        sourceBrownianInitialSigma (englishBrownianAnticipative 1)]
      =ᵐ[brownianSourceVectorProbability 1] fun _ => (0 : ℝ) := by
  have h := condExp_congr_ae (m := sourceBrownianInitialSigma (englishBrownianAnticipative 1))
    (englishBrownianAnticipative_singleton_zero_ae t ht)
  rw [condExp_const ((englishBrownianAnticipative_isEnglish 1).measurable 0).comap_le] at h
  exact h

/-- Every family of conditional-expectation versions valid at each fixed
time fails continuity at1 almost surely. Countably many times suffice,
so the conclusion does not select pointwise values on null conditioning events. -/
theorem englishBrownian_conditional_heat_no_continuous_version
    (V : ℝ≥0 → BrownianSourceVectorSample 1 → ℝ)
    (hV : ∀ t, V t =ᵐ[brownianSourceVectorProbability 1]
      (brownianSourceVectorProbability 1)[(fun ω =>
        englishHeatSingletonTest (englishBrownianAnticipative 1 t ω)) |
          sourceBrownianInitialSigma (englishBrownianAnticipative 1)]) :
    ∀ᵐ ω ∂brownianSourceVectorProbability 1, ¬ ContinuousAt (fun t => V t ω) 1 := by
  have h1 : V 1 =ᵐ[brownianSourceVectorProbability 1] fun _ => (1 : ℝ) := by
    simpa only [englishBrownianAnticipative_initial_conditional_singleton] using hV 1
  have hs : ∀ᵐ ω ∂brownianSourceVectorProbability 1,
      ∀ n, V (englishHeatApproachOne n) ω=0 := by
    apply ae_all_iff.mpr
    intro n
    exact (hV _).trans (englishBrownianAnticipative_conditional_singleton_zero_ae _
      (englishHeatApproachOne_gt n))
  filter_upwards [h1,hs] with ω hω hsω
  intro hc
  have hlim := hc.tendsto.comp englishHeatApproachOne_tendsto
  have hzero : Tendsto (fun n => V (englishHeatApproachOne n) ω) atTop (𝓝 0) := by
    simpa only [hsω] using (tendsto_const_nhds (x := (0 : ℝ)))
  have he := tendsto_nhds_unique hlim hzero
  rw [hω] at he
  norm_num at he

/-- In the source's real time variable, no fixed-time-correct conditional
version of this particular test is classically differentiable at1 almost surely. -/
theorem englishBrownian_conditional_heat_no_differentiable_version
    (V : ℝ → BrownianSourceVectorSample 1 → ℝ)
    (hV : ∀ t : ℝ≥0, V t =ᵐ[brownianSourceVectorProbability 1]
      (brownianSourceVectorProbability 1)[(fun ω =>
        englishHeatSingletonTest (englishBrownianAnticipative 1 t ω)) |
          sourceBrownianInitialSigma (englishBrownianAnticipative 1)]) :
    ∀ᵐ ω ∂brownianSourceVectorProbability 1,
      ¬ DifferentiableAt ℝ (fun t => V t ω) 1 := by
  have h := englishBrownian_conditional_heat_no_continuous_version
    (fun t ω => V t ω) hV
  filter_upwards [h] with ω hω
  intro hd
  apply hω
  exact ContinuousAt.comp (f := fun t : ℝ≥0 => (t : ℝ)) (g := fun t : ℝ => V t ω)
    (x := (1 : ℝ≥0)) hd.continuousAt NNReal.continuous_coe.continuousAt

end ProSto.Brownian
