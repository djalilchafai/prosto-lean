import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A bounded real path is recovered from a sufficiently small rational
Fourier phase by arcsine. This derives real one-sided limits without any
extra moments or a supplied real path-limit contract. -/
open Filter Real Set
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_small_positive_rational_phase (B : ℝ) :
    ∃ θ : ℚ, 0 < (θ : ℝ) ∧ (θ : ℝ)*B ≤ Real.pi/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (2*|B|/Real.pi))
  have hkpos : 0 < (k : ℝ) := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_left _ _) hk)
  have hquot : 2*|B|/Real.pi < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hpi := (div_lt_iff₀ Real.pi_pos).mp hquot
  refine ⟨(k : ℚ)⁻¹,?_,?_⟩
  · push_cast
    exact inv_pos.mpr hkpos
  · push_cast
    rw [inv_mul_eq_div,div_le_iff₀ hkpos]
    nlinarith [le_abs_self B]

theorem stableLevy_real_limit_of_phase {ι : Type*} (F : Filter ι) (x : ι → ℝ)
    (B θ : ℝ) (hθ : 0 < θ) (hsmall : θ*B ≤ Real.pi/2)
    (hbound : ∀ᶠ i in F, |x i| ≤ B) (c : ℂ)
    (hc : Tendsto (fun i => Complex.exp (((θ*x i : ℝ) : ℂ)*Complex.I)) F (𝓝 c)) :
    Tendsto x F (𝓝 (Real.arcsin c.im/θ)) := by
  have him := Complex.continuous_im.continuousAt.tendsto.comp hc
  simp only [Function.comp_def,Complex.exp_ofReal_mul_I_im] at him
  have ha := (Real.continuous_arcsin.continuousAt.tendsto.comp him).div_const θ
  apply ha.congr'
  filter_upwards [hbound] with i hi
  have harg : |θ*x i| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hθ]
    exact (mul_le_mul_of_nonneg_left hi hθ.le).trans hsmall
  change Real.arcsin (Real.sin (θ*x i))/θ = x i
  rw [Real.arcsin_sin (abs_le.mp harg).1 (abs_le.mp harg).2]
  field_simp

end ProSto.Basics
