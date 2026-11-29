import ProSto.Brownian.SourceLILGeometricUpperBounds

/-! English D27. Early geometric scales can lie outside the logarithm
domain printed in the proof. -/
open Filter Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_lil_geometric_domain_counterexample :
    let θ : ℝ≥0 := ⟨Real.exp (-(1/2:ℝ)),(Real.exp_pos _).le⟩
    let δ := (1/2:ℝ)
    let n := (1:ℕ)
    let r := ((θ^n : ℝ≥0):ℝ)
    let h := lliSmallTimeScale (θ^n)
    let α := (1+δ)*h/r
    let β := h/2
    0<θ ∧ θ<1 ∧ 0<δ ∧ δ<1 ∧ 1≤n ∧ Real.exp (-1)<r ∧
    2*r*Real.log (Real.log (1/r)) < 0 ∧ h=0 ∧
    Real.exp (-α*β) < ((n:ℝ)*Real.log (1/(θ:ℝ)))^(-(1+δ)) := by
  dsimp only
  let θ : ℝ≥0 := ⟨Real.exp (-(1/2:ℝ)),(Real.exp_pos _).le⟩
  have hθ : (θ:ℝ) = Real.exp (-(1/2:ℝ)) := rfl
  have hp : 0 < θ := Real.exp_pos _
  have ht : θ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd : Real.exp (-1) < (θ:ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have he : Real.log (1/(θ:ℝ)) = 1/2 := by rw [one_div,Real.log_inv,hθ,Real.log_exp]; ring
  have hinner : 2*(θ:ℝ)*Real.log (Real.log (1/(θ:ℝ))) < 0 := by
    rw [he]; exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (by norm_num) (by norm_num))
  have hz : lliSmallTimeScale θ = 0 := Real.sqrt_eq_zero_of_nonpos hinner.le
  have hdif : (1:ℝ) < (1/2:ℝ)^(-(1+1/2:ℝ)) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
    (by norm_num) (by norm_num) (by norm_num)
  change 0<θ ∧ θ<1 ∧ (0:ℝ)<1/2 ∧ (1/2:ℝ)<1 ∧ 1≤(1:ℕ) ∧
    Real.exp (-1)<((θ^(1:ℕ):ℝ≥0):ℝ) ∧
    2*((θ^(1:ℕ):ℝ≥0):ℝ)*Real.log (Real.log (1/((θ^(1:ℕ):ℝ≥0):ℝ))) < 0 ∧
    lliSmallTimeScale (θ^(1:ℕ))=0 ∧
    Real.exp (-((1+1/2)*lliSmallTimeScale (θ^(1:ℕ))/((θ^(1:ℕ):ℝ≥0):ℝ))*(lliSmallTimeScale (θ^(1:ℕ))/2)) <
      (((1:ℕ):ℝ)*Real.log (1/(θ:ℝ)))^(-(1+1/2:ℝ))
  simp only [pow_one,Nat.cast_one,one_mul]
  refine ⟨hp,ht,by norm_num,by norm_num,le_rfl,hd,hinner,hz,?_⟩
  simpa only [hz,mul_zero,zero_div,neg_zero,Real.exp_zero,he] using hdif

theorem english_lil_geometric_scales_eventually_valid (θ : ℝ≥0) (hθ : θ < 1) :
    ∀ᶠ n : ℕ in atTop, ((θ^n : ℝ≥0):ℝ) < Real.exp (-1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ θ from θ.property)
    (show (θ:ℝ) < 1 from hθ)).eventually_lt_const (Real.exp_pos (-1))
  simpa using h
end ProSto.Brownian
