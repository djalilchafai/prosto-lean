import ProSto.Brownian.GaussianInverseSquareDensity

/-! Analytic profile of the printed hitting density. Positive-time derivatives
are derived from the displayed formula, not assumed as a mode contract. -/
open MeasureTheory ProbabilityTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem brownianLevyDensityReal_hasDerivAt (a t : ℝ) (ht : 0<t) :
    HasDerivAt (brownianLevyDensityReal a)
      (brownianLevyDensityReal a t * (a^2-3*t)/(2*t^2)) t := by
  have hdpos : 0<2*Real.pi*t^3 := by positivity
  have hspos : 0<Real.sqrt (2*Real.pi*t^3) := Real.sqrt_pos.mpr hdpos
  have hd := (((hasDerivAt_id t).pow 3).const_mul (2*Real.pi)).sqrt hdpos.ne'
  have he := (((hasDerivAt_const t (-(a^2))).div ((hasDerivAt_id t).const_mul 2) (by simp [ht.ne']))).exp
  have hf := ((hasDerivAt_const t |a|).div hd hspos.ne').mul he
  have heq : brownianLevyDensityReal a =ᶠ[𝓝 t]
      (fun s : ℝ => |a|/Real.sqrt (2*Real.pi*s^3)*Real.exp (-(a^2)/(2*s))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    change 0<s at hs
    simp [brownianLevyDensityReal,hs]
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert hf using 1 <;> try rfl
  simp only [brownianLevyDensityReal,ite_eq_left ht,
    Pi.div_apply,Pi.pow_apply,id_eq, Nat.cast_ofNat]
  have hs2 : Real.sqrt (2*Real.pi*t^3)^2=2*Real.pi*t^3 := Real.sq_sqrt hdpos.le
  field_simp
  rw [hs2]
  ring

end ProSto.Brownian
