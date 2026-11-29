import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ProSto.Gaussian.MaxwellRadialDerivativeConstant

/-!
# The affine radial potential in Maxwell's smooth-density argument

Source: `ch-gaussiennes.tex`, proof of `maxwell`, smooth positive-density
case, lines 406–418. After the two-coordinate argument makes `g'` constant,
the course uses continuity at radius zero and the mean value theorem to get
`g(u)=a*u+b` on the nonnegative radii, then substitutes this into
`f(x)=exp(g(|x|²))`.

This module formalizes that passage from the already-traced derivative
independence premise. It does not prove that the density is integrable, that
`a<0`, or the Gaussian normalization; those are the following source steps.
-/

namespace ProSto.Gaussian

/-- A constant radial derivative on positive radii, together with continuity
at zero, gives the affine formula on all nonnegative radii. This is the
mean-value-theorem step in the proof of `maxwell`, lines 416–417. -/
theorem maxwell_radial_potential_affine
    (g : ℝ → ℝ)
    (hDepends : ∀ a b c : ℝ, a ≠ 0 →
      2 * deriv g (a ^ 2 + b ^ 2) * a = 2 * deriv g (a ^ 2 + c ^ 2) * a)
    (hContinuous : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hDifferentiable : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x) :
    ∃ a b : ℝ, ∀ u : ℝ, 0 ≤ u → g u = a * u + b := by
  have hderivConst : ∀ u v : ℝ, 0 < u → 0 < v → deriv g u = deriv g v :=
    ProSto.Gaussian.MaxwellRadialDerivativeConstant.radialDerivative_constant_on_pos
      (fun x => deriv g x) hDepends
  let a := deriv g 1
  refine ⟨a, g 0, ?_⟩
  intro u hu
  by_cases hu0 : u = 0
  · simp [hu0, a]
  · have huPos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hcont : ContinuousOn g (Set.Icc 0 u) :=
      hContinuous.mono (Set.Icc_subset_Ici_self)
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 u) := by
      intro x hx
      exact (hDifferentiable x hx.1).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g huPos hcont hdiff
    have hcPos : 0 < c := hc.1
    have hdc : deriv g c = a := by
      dsimp [a]
      exact hderivConst c 1 hcPos zero_lt_one
    have hslope' : (g u - g 0) / (u - 0) = a := by
      rw [← hslope, hdc]
    have hu_ne : u ≠ 0 := hu0
    dsimp [a]
    have hEq : g u - g 0 = a * u := by
      have := (div_eq_iff (sub_ne_zero.mpr hu_ne)).mp hslope'
      simpa [mul_comm] using this
    linarith

/-- Substituting the affine radial potential into the radial density gives the
exponential quadratic profile displayed in `maxwell`, line 418. The coordinate
sum is the squared Euclidean norm in the standard basis. -/
theorem maxwell_radial_density_profile
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ)
    (a b : ℝ)
    (hAffine : ∀ u : ℝ, 0 ≤ u → g u = a * u + b)
    (hRadial : ∀ x : Fin n → ℝ,
      f x = Real.exp (g (∑ i : Fin n, (x i) ^ 2))) :
    ∀ x : Fin n → ℝ,
      f x = Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) := by
  intro x
  calc
    f x = Real.exp (g (∑ i : Fin n, (x i) ^ 2)) := hRadial x
    _ = Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) := by
      rw [hAffine _ (Finset.sum_nonneg fun i _ => sq_nonneg (x i))]

end ProSto.Gaussian
