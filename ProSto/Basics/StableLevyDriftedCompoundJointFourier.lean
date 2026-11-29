import ProSto.Basics.StableLevyCompoundPathJointFourier

/-! An actual compound path with an arbitrary deterministic linear drift.
No first moment of the mark law is required; bounded canonical compensation
will be substituted for the large-jump marks. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyDriftedCompoundPath (d rate : ℝ) (ω : StableLevyCompoundPathSample) (t : ℝ≥0) : ℝ :=
  stableLevyCompoundPath ω t-rate*(t : ℝ)*d


theorem stableLevyDriftedCompoundPath_joint_fourier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (d : ℝ) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevyDriftedCompoundPath d rate ω (u j.succ)-
      stableLevyDriftedCompoundPath d rate ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
      ∂stableLevyCompoundPathInput μ rate) =
      ∏ j : Fin k,Complex.exp (((rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)) : ℝ) : ℂ)*
        (charFun μ (θ j)-1-(((θ j*d : ℝ) : ℂ)*Complex.I))) := by
  let Q := stableLevyCompoundPathInput μ rate
  let A : Fin k → ℂ := fun j => Complex.exp (-(((rate*((u j.succ : ℝ)-(u j.castSucc : ℝ))*d*θ j : ℝ) : ℂ)*Complex.I))
  let F : Fin k → StableLevyCompoundPathSample → ℂ := fun j ω => Complex.exp
    ((((stableLevyCompoundPath ω (u j.succ)-stableLevyCompoundPath ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  have hpoint (ω : StableLevyCompoundPathSample) :
      (∏ j : Fin k,Complex.exp ((((stableLevyDriftedCompoundPath d rate ω (u j.succ)-
        stableLevyDriftedCompoundPath d rate ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)) =
        (∏ j : Fin k,A j)*(∏ j : Fin k,F j ω) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    dsimp only [A,F,stableLevyDriftedCompoundPath]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  change (∏ j : Fin k,A j)*(∫ ω,∏ j : Fin k,F j ω ∂Q) = _
  rw [show (∫ ω,∏ j : Fin k,F j ω ∂Q) =
      ∏ j : Fin k,Complex.exp (((Real.toNNReal (rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)))) : ℂ)*(charFun μ (θ j)-1)) from
    stableLevyCompoundPath_joint_fourier μ rate hr u hu θ,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  dsimp only [A]
  rw [← Complex.exp_add]
  have hnonneg : 0 ≤ rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)) :=
    mul_nonneg hr.le (sub_nonneg.mpr (show (u j.castSucc : ℝ) ≤ (u j.succ : ℝ) from hu (Fin.castSucc_le_succ j)))
  have he : ((Real.toNNReal (rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)))) : ℂ) =
      ((rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast Real.coe_toNNReal _ hnonneg
  rw [he]
  congr 1
  push_cast
  ring

end ProSto.Basics
