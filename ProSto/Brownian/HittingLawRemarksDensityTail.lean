import ProSto.Brownian.GaussianInverseSquareDensity

/-! The density has exponent minus three-halves. The exponent minus one-half
belongs to survival, not to the density. This stage establishes the density
normalization/asymptotic and does not assume a desired tail contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem brownianLevyDensityReal_normalized (a t : ℝ) (ht : 0<t) :
    brownianLevyDensityReal a t * (t*Real.sqrt t) =
      |a|/Real.sqrt (2*Real.pi)*Real.exp (-(a^2)/(2*t)) := by
  have hs : Real.sqrt (2*Real.pi*t^3)=Real.sqrt (2*Real.pi)*(t*Real.sqrt t) := by
    rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
    have he : t^3=t^2*t := by ring
    rw [he,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,abs_of_pos ht]
  rw [brownianLevyDensityReal,ite_eq_left ht,hs]
  have hsp : 0<Real.sqrt t := Real.sqrt_pos.mpr ht
  field_simp

theorem brownianLevyDensityReal_density_tail (a : ℝ) :
    Tendsto (fun t : ℝ => brownianLevyDensityReal a t*(t*Real.sqrt t)) atTop
      (𝓝 (|a|/Real.sqrt (2*Real.pi))) := by
  have he : Tendsto (fun t : ℝ => -(a^2)/(2*t)) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => (-(a^2)/2)*t⁻¹) atTop (𝓝 ((-(a^2)/2)*0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    convert (hh : Tendsto (fun t : ℝ => (-(a^2)/2)*t⁻¹) atTop (𝓝 ((-(a^2)/2)*0))) using 1 <;>
      simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm]
  have hh : Tendsto (fun t : ℝ => |a|/Real.sqrt (2*Real.pi)*Real.exp (-(a^2)/(2*t)))
      atTop (𝓝 ((|a|/Real.sqrt (2*Real.pi))*Real.exp 0)) := tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp he)
  have heq : (fun t : ℝ => brownianLevyDensityReal a t*(t*Real.sqrt t)) =ᶠ[atTop]
      (fun t : ℝ => |a|/Real.sqrt (2*Real.pi)*Real.exp (-(a^2)/(2*t))) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact brownianLevyDensityReal_normalized a t ht
  apply Filter.Tendsto.congr' heq.symm
  simpa using hh

/-- The displayed density cannot have a positive t^(-1/2) lower-tail
coefficient; that exponent belongs to survival instead. -/
theorem brownianLevyDensityReal_sqrt_normalized_zero (a : ℝ) :
    Tendsto (fun t : ℝ => brownianLevyDensityReal a t*Real.sqrt t) atTop (𝓝 0) := by
  have hh := (brownianLevyDensityReal_density_tail a).div_atTop tendsto_id
  apply Filter.Tendsto.congr' _ hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change brownianLevyDensityReal a t*(t*Real.sqrt t)/t=brownianLevyDensityReal a t*Real.sqrt t
  field_simp

theorem brownianLevyDensityReal_not_survival_exponent (a : ℝ) :
    ¬∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, ∀ t : ℝ, R ≤ t →
      C/Real.sqrt t ≤ brownianLevyDensityReal a t := by
  rintro ⟨C,hC,R,hR⟩
  have hh := (brownianLevyDensityReal_sqrt_normalized_zero a).eventually
    (gt_mem_nhds hC)
  obtain ⟨t,ht,hT,hpos⟩ := (hh.and ((eventually_ge_atTop R).and (eventually_gt_atTop (0:ℝ)))).exists
  have hlow := (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mp (hR t hT)
  exact (not_lt_of_ge hlow) ht

end ProSto.Brownian
