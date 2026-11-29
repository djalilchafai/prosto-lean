import ProSto.Poisson.GeoExpSourceGeometricCharacteristic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The source geometric-series Fourier fraction has the exponential limit.
The array index k denotes the source positive index n=k+1. -/
open MeasureTheory ProbabilityTheory Complex Filter Topology
noncomputable section
namespace ProSto.Poisson

private theorem sourceGeoExp_scaledExpDifference (ξ : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1) *
      (1 - Complex.exp ((ξ : ℂ) / ((n : ℂ)+1) * I))) atTop (𝓝 (-(ξ : ℂ) * I)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hc : Tendsto (fun n : ℕ => (((n : ℝ)+1)⁻¹ : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hn
  let z : ℕ → ℂ := fun n => (ξ : ℂ) / ((n : ℂ)+1) * I
  have hz : Tendsto z atTop (𝓝 0) := by
    have hh := (hc.const_mul (ξ : ℂ)).mul_const I
    simpa only [z, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Function.comp_def, mul_zero, zero_mul, div_eq_mul_inv] using hh
  have hξC : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have hnC (n : ℕ) : (n : ℂ)+1 ≠ 0 := by
    have hh : (n+1 : ℕ) ≠ 0 := Nat.succ_ne_zero n
    exact_mod_cast hh
  have hne : ∀ n, z n ≠ 0 := fun n => mul_ne_zero (div_ne_zero hξC (hnC n)) I_ne_zero
  have hw : Tendsto z atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Filter.Eventually.of_forall hne⟩
  have hs := (Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp hw
  have hr : Tendsto (fun n => (z n)⁻¹ * (Complex.exp (z n) - 1)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using hs
  have hh := hr.const_mul (-(ξ : ℂ) * I)
  simp only [mul_one] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall fun n => by
    dsimp only [z]
    field_simp [hξC, hnC n, I_ne_zero]
    ring

/-- The exact rational fraction from the source Fourier calculation. -/
theorem sourceGeoExp_characteristic_fraction_tendsto (p : ℕ → unitInterval)
    (rate : ℝ) (hrate : 0 < rate)
    (hnp : Tendsto (fun n : ℕ => ((n : ℝ)+1) * (p n : ℝ)) atTop (𝓝 rate)) (ξ : ℝ) :
    Tendsto (fun n : ℕ =>
      (((n : ℂ)+1) * (p n : ℂ) * Complex.exp ((ξ : ℂ) / ((n : ℂ)+1) * I)) /
      (((n : ℂ)+1) * (1 - Complex.exp ((ξ : ℂ) / ((n : ℂ)+1) * I)) +
        ((n : ℂ)+1) * (p n : ℂ) * Complex.exp ((ξ : ℂ) / ((n : ℂ)+1) * I))) atTop
      (𝓝 ((rate : ℂ) / ((rate : ℂ) - ξ * I))) := by
  have hnc : Tendsto (fun n : ℕ => ((n : ℂ)+1) * (p n : ℂ)) atTop (𝓝 (rate : ℂ)) := by
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hnp
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Function.comp_def] using hh
  have hn : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hz : Tendsto (fun n : ℕ => (ξ : ℂ) / ((n : ℂ)+1) * I) atTop (𝓝 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hn
    have hh := (hc.const_mul (ξ : ℂ)).mul_const I
    simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_zero, Function.comp_def, mul_zero, zero_mul, div_eq_mul_inv] using hh
  have he : Tendsto (fun n : ℕ => Complex.exp ((ξ : ℂ) / ((n : ℂ)+1) * I)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.exp_zero] using Complex.continuous_exp.continuousAt.tendsto.comp hz
  have hnum := hnc.mul he
  simp only [mul_one] at hnum
  have hden := (sourceGeoExp_scaledExpDifference ξ).add hnum
  have hne : -(ξ : ℂ)*I + rate ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp at hr
    linarith
  have hh := hnum.div hden hne
  convert hh using 1
  congr 2
  ring

end ProSto.Poisson
