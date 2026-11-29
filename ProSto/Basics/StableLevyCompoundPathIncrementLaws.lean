import ProSto.Basics.StableLevyCompoundPathJointFourier
import ProSto.Basics.StableLevyRealVectorFourierIntegral

/-! Actual independent compound-Poisson increments on the explicit
clock-times-marks space, recovered from the derived joint Fourier
identity. Repeated times and empty increment families are included. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_increment_vector_hasLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) :
    HasLaw (fun ω : StableLevyCompoundPathSample => fun j : Fin k =>
      stableLevyCompoundPath ω (u j.succ)-stableLevyCompoundPath ω (u j.castSucc))
      (Measure.pi (fun j : Fin k => stableLevyCompoundPoissonLaw μ
        (Real.toNNReal (rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)))))) (stableLevyCompoundPathInput μ rate) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let Y : Fin k → StableLevyCompoundPathSample → ℝ := fun j ω =>
    stableLevyCompoundPath ω (u j.succ)-stableLevyCompoundPath ω (u j.castSucc)
  have hm (j : Fin k) : Measurable (Y j) := (stableLevyCompoundPath_measurable _).sub (stableLevyCompoundPath_measurable _)
  have hvec : Measurable (fun ω => fun j => Y j ω) := measurable_pi_iff.mpr hm
  refine ⟨hvec.aemeasurable,?_⟩
  apply charFun_eq_pi_iff.mp
  intro θ
  rw [Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable hvec]
  change charFun (Q.map (fun ω => toLp 2 (fun j => Y j ω))) θ = _
  rw [stableLevy_real_vector_fourier_integral Q Y hm θ]
  change (∫ ω, ∏ j : Fin k, Complex.exp ((((stableLevyCompoundPath ω (u j.succ)-
      stableLevyCompoundPath ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I) ∂Q) = _
  rw [stableLevyCompoundPath_joint_fourier μ rate hr u hu (fun j => θ j)]
  simp_rw [stableLevyCompoundPoissonLaw_characteristic]

theorem stableLevyCompoundPath_increments_independent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) :
    iIndepFun (fun j : Fin k => fun ω : StableLevyCompoundPathSample =>
      stableLevyCompoundPath ω (u j.succ)-stableLevyCompoundPath ω (u j.castSucc)) (stableLevyCompoundPathInput μ rate) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let ν := fun j : Fin k => stableLevyCompoundPoissonLaw μ
    (Real.toNNReal (rate*((u j.succ : ℝ)-(u j.castSucc : ℝ))))
  let Q := stableLevyCompoundPathInput μ rate
  let Z := fun ω : StableLevyCompoundPathSample => fun j : Fin k =>
    stableLevyCompoundPath ω (u j.succ)-stableLevyCompoundPath ω (u j.castSucc)
  have hm : Measurable Z := measurable_pi_iff.mpr (fun j =>
    (stableLevyCompoundPath_measurable _).sub (stableLevyCompoundPath_measurable _))
  have hl := stableLevyCompoundPath_increment_vector_hasLaw μ rate hr u hu
  exact stableLevy_independence_pullback Q (Measure.pi ν) Z (hl.measurePreserving hm)
    (fun j (x : Fin k → ℝ) => x j) (fun j => measurable_pi_apply j)
    (iIndepFun_pi (fun _ => measurable_id.aemeasurable) : iIndepFun (fun j (x : Fin k → ℝ) => x j) (Measure.pi ν))

end ProSto.Basics
