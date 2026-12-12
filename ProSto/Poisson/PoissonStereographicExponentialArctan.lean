import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A calculus obstruction to uniform arclength under inverse
stereographic projection. The exponential CDF cannot equal the normalized
arclength CDF `2 arctan(t)/π` on the positive time axis. This is an analytic
prerequisite, not yet a theorem about an actual Poisson process. -/
open Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem poissonStereographic_derivative_eq_on_positive {f g : ℝ → ℝ}
    {t a b : ℝ} (ht : 0 < t) (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (he : ∀ s : ℝ, 0 < s → f s = g s) : a = b := by
  apply hf.unique (hg.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioi.eventually_mem (show t ∈ Set.Ioi 0 from ht)] with s hs
  exact he s hs

theorem poissonStereographic_exponential_cdf_not_arctan (rate : ℝ) (hr : 0 < rate) :
    ¬ ∀ t : ℝ, 0 < t → 1-Real.exp (-rate*t) = (2/Real.pi)*Real.arctan t := by
  intro he
  have hfirst (t : ℝ) (ht : 0 < t) :
      rate*Real.exp (-rate*t) = (2/Real.pi)/(1+t^2) := by
    have hex : HasDerivAt (fun s : ℝ => Real.exp (-rate*s))
        (Real.exp (-rate*t)*(-rate)) t := by
      convert (Real.hasDerivAt_exp (-rate*t)).comp t ((hasDerivAt_id t).const_mul (-rate)) using 1 <;> simp [Function.comp_def]
    have hl : HasDerivAt (fun s : ℝ => 1-Real.exp (-rate*s))
        (rate*Real.exp (-rate*t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hex using 1 <;> simp <;> ring
    have hright : HasDerivAt (fun s : ℝ => (2/Real.pi)*Real.arctan s)
        ((2/Real.pi)/(1+t^2)) t := by
      convert (Real.hasDerivAt_arctan t).const_mul (2/Real.pi) using 1 <;> ring
    exact poissonStereographic_derivative_eq_on_positive ht hl hright he
  have hsecond (t : ℝ) (ht : 0 < t) :
      -(rate^2)*Real.exp (-rate*t) = -(4/Real.pi)*t/(1+t^2)^2 := by
    have hex : HasDerivAt (fun s : ℝ => Real.exp (-rate*s))
        (Real.exp (-rate*t)*(-rate)) t := by
      convert (Real.hasDerivAt_exp (-rate*t)).comp t ((hasDerivAt_id t).const_mul (-rate)) using 1 <;> simp [Function.comp_def]
    have hl : HasDerivAt (fun s : ℝ => rate*Real.exp (-rate*s))
        (-(rate^2)*Real.exp (-rate*t)) t := by
      convert hex.const_mul rate using 1 <;> ring
    have hright : HasDerivAt (fun s : ℝ => (2/Real.pi)/(1+s^2))
        (-(4/Real.pi)*t/(1+t^2)^2) t := by
      convert (hasDerivAt_const t (2/Real.pi)).div
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)) (by change (1+t^2 : ℝ) ≠ 0; positivity) using 1 <;> (try simp [Pi.add_apply,Pi.pow_apply,Function.comp_def]) <;> (try funext u) <;> (try simp only [Pi.div_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
    exact poissonStereographic_derivative_eq_on_positive ht hl hright hfirst
  have h1 := hfirst 1 (by norm_num)
  have h11 := hsecond 1 (by norm_num)
  norm_num at h1 h11
  field_simp [Real.pi_ne_zero] at h1 h11
  have hfactor : (rate-1)*(rate*Real.exp (-rate)*Real.pi) = 0 := by nlinarith
  have hpos : 0 < rate*Real.exp (-rate)*Real.pi := mul_pos (mul_pos hr (Real.exp_pos _)) Real.pi_pos
  have hr1 : rate = 1 := by
    have hh := (mul_eq_zero.mp hfactor).resolve_right hpos.ne'
    linarith
  have h2 := hfirst 2 (by norm_num)
  have h22 := hsecond 2 (by norm_num)
  rw [hr1] at h2 h22
  norm_num at h2 h22
  field_simp [Real.pi_ne_zero] at h2 h22
  nlinarith

end ProSto.Poisson
