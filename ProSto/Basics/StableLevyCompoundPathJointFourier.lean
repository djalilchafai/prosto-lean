import ProSto.Basics.StableLevyCompoundPathConditionalFourier
import ProSto.Basics.StableLevyCompoundClockIncrements

/-! Actual compound-path finite increment Fourier factors, after the
proved conditional identity, tower property, independent actual Poisson
clock increments, and their power expectations. No moments are used. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_joint_fourier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ ω, ∏ j : Fin k, Complex.exp ((((stableLevyCompoundPath ω (u j.succ)-
        stableLevyCompoundPath ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I) ∂stableLevyCompoundPathInput μ rate) =
      ∏ j : Fin k, Complex.exp (((Real.toNNReal (rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)))) : ℂ)*(charFun μ (θ j)-1)) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let C : StableLevyCompoundPathSample → (Fin (k+1) → ℕ) := fun ω i => sourcePoissonCount ω.1.val (u i)
  let N : Fin k → StableLevyCompoundPathSample → ℕ := fun j ω => C ω j.succ-C ω j.castSucc
  have hC : Measurable C := measurable_pi_iff.mpr (fun i => (measurable_sourcePoissonCount _).comp
    (measurable_subtype_coe.comp measurable_fst))
  have hN (j : Fin k) : Measurable (N j) :=
    ((measurable_pi_apply j.succ).comp hC).sub ((measurable_pi_apply j.castSucc).comp hC)
  have hCE := stableLevyCompoundPath_conditional_fourier μ rate hr u hu θ
  have hInt := integral_congr_ae hCE
  rw [integral_condExp hC.comap_le] at hInt
  have hNi : iIndepFun N Q := stableLevyCompoundPath_count_increments_independent μ rate hr u hu
  have hprod := hNi.integral_fun_prod_comp (fun j => (hN j).aemeasurable)
    (f := fun j (m : ℕ) => charFun μ (θ j)^m) (fun j => by fun_prop)
  calc
    _ = (∫ ω, ∏ j : Fin k, charFun μ (θ j)^N j ω ∂Q) := hInt
    _ = ∏ j : Fin k, ∫ ω, charFun μ (θ j)^N j ω ∂Q := hprod
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      have hh := insurancePoissonPower_expectation Q (N j)
        (Real.toNNReal (rate*((u j.succ : ℝ)-(u j.castSucc : ℝ))))
        (stableLevyCompoundPath_count_increment_hasLaw μ rate hr (u j.castSucc) (u j.succ) (hu (Fin.castSucc_le_succ j)))
        (charFun μ (θ j))
      rw [hh]
      congr 1
      ring

end ProSto.Basics
