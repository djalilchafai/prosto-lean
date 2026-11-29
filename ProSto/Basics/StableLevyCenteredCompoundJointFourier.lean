import ProSto.Basics.StableLevyCenteredCompoundGrid

/-! The joint Fourier identity of the actual linearly compensated compound
process. It is obtained algebraically from the proved original compound
increment law, with the compensator's actual mark mean. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyCenteredCompoundPath_joint_fourier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevyCenteredCompoundPath μ rate ω (u j.succ)-
      stableLevyCenteredCompoundPath μ rate ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
      ∂stableLevyCompoundPathInput μ rate) =
      ∏ j : Fin k,Complex.exp (((rate*((u j.succ : ℝ)-(u j.castSucc : ℝ)) : ℝ) : ℂ)*
        (charFun μ (θ j)-1-(((θ j*(∫ x : ℝ,x ∂μ) : ℝ) : ℂ)*Complex.I))) := by
  let Q := stableLevyCompoundPathInput μ rate
  let A : Fin k → ℂ := fun j => Complex.exp (-(((rate*((u j.succ : ℝ)-(u j.castSucc : ℝ))*(∫ x : ℝ,x ∂μ)*θ j : ℝ) : ℂ)*Complex.I))
  let F : Fin k → StableLevyCompoundPathSample → ℂ := fun j ω => Complex.exp
    ((((stableLevyCompoundPath ω (u j.succ)-stableLevyCompoundPath ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  have hpoint (ω : StableLevyCompoundPathSample) :
      (∏ j : Fin k,Complex.exp ((((stableLevyCenteredCompoundPath μ rate ω (u j.succ)-
        stableLevyCenteredCompoundPath μ rate ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)) =
        (∏ j : Fin k,A j)*(∏ j : Fin k,F j ω) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    dsimp only [A,F,stableLevyCenteredCompoundPath]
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
