import Mathlib.Probability.BrownianMotion.Basic

/-!
# Gaussian covariance under time inversion

Source: `ch-brownien.tex`, proof of Corollary `bmt`, lines 953–959. The
source first checks that `t ↦ t B_(1/t)` is centered Gaussian and has Brownian
covariance, then handles path continuity separately. This module formalizes
the first checks, including the value zero at time zero. The source's final
continuity argument at zero uses the almost-sure Brownian strong law and is
not asserted here.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Time inversion of a process, with value zero at time zero. -/
noncomputable def timeInvertedPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (t : ℝ) * B (t⁻¹) ω

/-- A time-inverted Brownian process remains a centered Gaussian process.
Each finite collection is obtained by coordinatewise scalar multiplication
of values of the original Gaussian process, as in the source proof. -/
theorem timeInverted_isGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (timeInvertedPath B) P := by
  have h := (hB.isGaussianProcess.comp_right (fun t : ℝ≥0 => t⁻¹)).comp_left
    (fun t : ℝ≥0 => (t : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  change IsGaussianProcess (fun (t : ℝ≥0) ω => (t : ℝ) * B (t⁻¹) ω) P
  exact h

/-- The inverted process is centered, including at time zero. -/
theorem timeInverted_mean_zero
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    P[timeInvertedPath B t] = 0 := by
  change P[fun ω => (t : ℝ) * B (t⁻¹) ω] = 0
  rw [integral_const_mul, hB.integral_eval, mul_zero]

/-- Time inversion preserves Brownian covariance. In the ordered case, the
reciprocal covariance is `1/t`, and multiplication by `s*t` leaves `s`, just
as in the displayed source calculation. -/
private theorem timeInverted_covariance_of_le
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    cov[timeInvertedPath B s, timeInvertedPath B t; P] = (s : ℝ) := by
  by_cases hs : s = 0
  · subst s
    have hzero : timeInvertedPath B 0 = fun _ : Ω => 0 := by
      funext ω
      simp [timeInvertedPath]
    rw [hzero]
    exact covariance_zero_left
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs
    have htpos : 0 < t := lt_of_lt_of_le hspos hst
    have hInv : t⁻¹ ≤ s⁻¹ := (inv_le_inv₀ htpos hspos).2 hst
    change cov[(fun ω => (s : ℝ) * B (s⁻¹) ω),
      (fun ω => (t : ℝ) * B (t⁻¹) ω); P] = (s : ℝ)
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hB.covariance_eval, min_eq_right hInv]
    have hsne : (s : ℝ) ≠ 0 := by exact_mod_cast hspos.ne'
    have htne : (t : ℝ) ≠ 0 := by exact_mod_cast htpos.ne'
    field_simp
    rw [div_eq_mul_inv]
    simpa using mul_inv_cancel₀ htne

/-- Time inversion preserves Brownian covariance. The reciprocal covariance is
`1/t`, and multiplication by `s*t` leaves `s`, just as in the displayed
source calculation. -/
theorem timeInverted_covariance
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    cov[timeInvertedPath B s, timeInvertedPath B t; P] = min (s : ℝ) (t : ℝ) := by
  by_cases hst : s ≤ t
  · rw [timeInverted_covariance_of_le hB hst, min_eq_left (by exact_mod_cast hst)]
  · have hts : t ≤ s := le_of_not_ge hst
    rw [covariance_comm]
    calc
      cov[timeInvertedPath B t, timeInvertedPath B s; P] = (t : ℝ) :=
        timeInverted_covariance_of_le hB hts
      _ = min (s : ℝ) (t : ℝ) := by
        rw [min_comm, min_eq_left (by exact_mod_cast hts)]

/-- The Gaussian, centered, and covariance checks in the source proof yield
the pre-Brownian finite-dimensional laws. Continuity at zero, and hence the
full Brownian conclusion, is the separate strong-law step in the course. -/
theorem timeInverted_isPreBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) :
    IsPreBrownianReal (timeInvertedPath B) P := by
  apply IsGaussianProcess.isPreBrownianReal_of_covariance
    (timeInverted_isGaussianProcess hB)
    (timeInverted_mean_zero hB)
  intro s t hst
  rw [timeInverted_covariance hB s t, min_eq_left (by exact_mod_cast hst)]

end ProSto.Brownian
