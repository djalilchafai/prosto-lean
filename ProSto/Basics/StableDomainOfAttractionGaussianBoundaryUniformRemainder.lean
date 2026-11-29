import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryRemainder

/-! A genuine original-law characteristic estimate at the Gaussian
infinite-variance boundary. It is derived from explicit moments and tails,
with no characteristic-limit premise. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_critical_cos_uniform_remainder (u : ℝ) (hu : u ≠ 0) (hu1 : |u| ≤ 1) :
    |(∫ x : ℝ, Real.cos (x*u) ∂paretoMeasure 1 2)-1+u^2*Real.log (1/|u|)| ≤
      (2*Real.exp 1+2)*u^2 := by
  let R : ℝ := 1/|u|
  have hpos : 0 < |u| := abs_pos.mpr hu
  have hR : 1 ≤ R := by
    change 1 ≤ 1/|u|
    exact (le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hu1)
  have huR : |u| * R ≤ 1 := by
    dsimp [R]
    rw [mul_one_div_cancel hpos.ne']
  have hh := stableDomain_critical_cos_remainder u R hR huR
  apply hh.trans
  calc
    _ ≤ (|u|^3*Real.exp 1)*(2*R)+2/(R^2) := by
      gcongr
      linarith
    _ = _ := by
      rw [← sq_abs u]
      dsimp [R]
      field_simp [hpos.ne']
      <;> ring

theorem stableDomainGaussianBoundaryLaw_characteristic_remainder (u : ℝ) (hu1 : |u| ≤ 1) :
    ‖charFun stableDomainGaussianBoundaryLaw u -
      ((1-u^2*Real.log (1/|u|) : ℝ) : ℂ)‖ ≤ (2*Real.exp 1+2)*u^2 := by
  by_cases hu : u = 0
  · subst u
    simp
  · rw [stableDomainGaussianBoundaryLaw_characteristic_cos]
    have he : (↑(∫ x : ℝ, Real.cos (x*u) ∂paretoMeasure 1 2) : ℂ) -
        ((1-u^2*Real.log (1/|u|) : ℝ) : ℂ) =
        (((∫ x : ℝ, Real.cos (x*u) ∂paretoMeasure 1 2)-1+u^2*Real.log (1/|u|) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact stableDomain_critical_cos_uniform_remainder u hu hu1

end ProSto.Basics
