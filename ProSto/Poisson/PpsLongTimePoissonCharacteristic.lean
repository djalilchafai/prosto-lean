import Mathlib

/-!
# Characteristic function of a centered, scaled Poisson law

Source: `ch-poisson.tex`, proof of `pps-lgn-tlc`, lines 979–982. The text
reduces the central-limit branch to characteristic functions using
`N_t ~ Poi(λt)`. This module makes that reduction explicit: it computes the
characteristic function of the centered and scaled Poisson law from Mathlib's
Poisson characteristic-function formula. The limit as `t → ∞` and Lévy's
theorem are separate steps and are not claimed here.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson

/-- The law of a real Poisson variable of mean `r`, centered at `r` and scaled
by `s`. The source instantiation is `r = λt`, `s = √t`. -/
noncomputable def centeredScaledPoissonLaw (r s : ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ => (x - r) / s) (Po(ℝ, Real.toNNReal r))

/-- Characteristic function of the source's centered and scaled Poisson law.
The formula is the direct affine transformation of `Poi(r)`'s characteristic
function. -/
theorem charFun_centeredScaledPoissonLaw
    (r s ξ : ℝ) (hr : 0 ≤ r) (hs : s ≠ 0) :
    charFun (centeredScaledPoissonLaw r s) ξ =
      Complex.exp ((r : ℂ) *
        (Complex.exp ((ξ / s) * Complex.I) - 1) -
        ((r / s) * ξ) * Complex.I) := by
  let μ : Measure ℝ := Po(ℝ, Real.toNNReal r)
  let a : ℝ := s⁻¹
  let c : ℝ := -r / s
  have hr' : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr
  have hfun : (fun x : ℝ => (x - r) / s) = fun x => a * x + c := by
    funext x
    simp [a, c]
    field_simp
    ring
  have hmap : Measure.map (fun x : ℝ => (x - r) / s) μ =
      (Measure.map (fun x : ℝ => a * x) μ).map (· + c) := by
    rw [hfun]
    rw [Measure.map_map (g := fun x : ℝ => x + c)
      (f := fun x : ℝ => a * x) (by fun_prop) (by fun_prop)]
    congr 1
  rw [centeredScaledPoissonLaw, hmap, charFun_map_add_const, charFun_map_mul,
    charFun_map_cast_poissonMeasure]
  simp only [Real.inner_apply]
  rw [hr', ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  simp [a, c]
  field_simp [hs]
  ring

/-- Characteristic function of the long-time Poisson fluctuation appearing in
`pps-lgn-tlc`: the Poisson rate is `λt` and the scale is `√t`. -/
theorem charFun_longTimePoissonFluctuationLaw
    (lam t ξ : ℝ) (hlam : 0 ≤ lam) (ht : 0 < t) :
    charFun (centeredScaledPoissonLaw (lam * t) (Real.sqrt t)) ξ =
      Complex.exp ((lam * t : ℂ) *
        (Complex.exp ((ξ / Real.sqrt t) * Complex.I) - 1) -
        (((lam * t) / Real.sqrt t) * ξ) * Complex.I) := by
  simpa only [Complex.ofReal_mul] using
    charFun_centeredScaledPoissonLaw (lam * t) (Real.sqrt t) ξ
      (mul_nonneg hlam ht.le) (ne_of_gt (Real.sqrt_pos.2 ht))

end ProSto.Poisson
