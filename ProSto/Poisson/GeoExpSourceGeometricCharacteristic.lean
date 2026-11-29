import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The actual positive-integer geometric law and the source Fourier
geometric-series calculation, with zero-index rescaling explicitly totalized. -/
open MeasureTheory ProbabilityTheory Complex Filter Topology
noncomputable section
namespace ProSto.Poisson

def sourceScaledPositiveGeometric (p : unitInterval) (n : ℕ) : Measure ℝ :=
  (geometricMeasure p).map (fun k : ℕ => ((k : ℝ) + 1) / n)

instance sourceScaledPositiveGeometric_probability (p : unitInterval) (n : ℕ) :
    IsProbabilityMeasure (sourceScaledPositiveGeometric p n) := by
  unfold sourceScaledPositiveGeometric
  infer_instance

theorem sourceScaledPositiveGeometric_charFun (p : unitInterval)
    (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (n : ℕ) (ξ : ℝ) :
    charFun (sourceScaledPositiveGeometric p n) ξ =
      (p : ℂ) * Complex.exp ((ξ / (n : ℝ) : ℝ) * I) /
        (1 - (1 - (p : ℂ)) * Complex.exp ((ξ / (n : ℝ) : ℝ) * I)) := by
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val h
    exact hp0.ne' (by simpa using hh)
  let z : ℂ := (ξ / (n : ℝ) : ℝ) * I
  let q : ℂ := (1 - (p : ℂ)) * Complex.exp z
  have he : ‖Complex.exp z‖ = 1 := by simp [Complex.norm_exp, z]
  have hq : ‖q‖ < 1 := by
    dsimp only [q]
    rw [norm_mul, he, mul_one]
    have hh : (1 : ℂ) - (p : ℂ) = ((1 - (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hh, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp1.le)]
    linarith
  rw [sourceScaledPositiveGeometric, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop), integral_geometricMeasure hp]
  have hs (k : ℕ) : ((1 - (p : ℝ)) ^ k * (p : ℝ)) •
      Complex.exp ((ξ : ℂ) * (((k : ℝ) + 1) / n) * I) =
      ((p : ℂ) * Complex.exp z) * q ^ k := by
    have ha : (ξ : ℂ) * (((k : ℝ) + 1) / n) * I = z + (k : ℂ) * z := by
      dsimp only [z]
      push_cast
      ring
    rw [ha, Complex.exp_add, Complex.exp_nat_mul]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, q, mul_pow]
    ring
  push_cast at hs ⊢
  simp_rw [hs]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  dsimp only [q, z]
  push_cast
  rfl

end ProSto.Poisson
