import Mathlib
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Affine change of variables for a density

Source: `ch-gaussiennes.tex`, proof of `gaudens`, nonsingular case,
lines 243–249. The source changes variables under `z ↦ m + A z` and accounts
for the Jacobian. This module specializes Mathlib's explicit change-of-
variables theorem to an invertible affine map: the inverse coordinate is
`A⁻¹(x-m)` and the factor is the absolute determinant of the inverse linear
map. It does not use a packaged Gaussian-density theorem. The Gaussian
normalizing factor, exponent simplification, and conversion of the Jacobian
factor to `det(K)⁻¹/²` are handled by separate source-linked steps.
-/

open MeasureTheory

namespace ProSto.Gaussian

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The affine homeomorphism `z ↦ m + A z` used in `gaudens`. -/
noncomputable def affineDensityHomeomorph
    (m : E) (A : E ≃L[ℝ] E) : E ≃ₜ E :=
  A.toHomeomorph.trans (Homeomorph.addLeft m)

/-- The density transformation formula for `z ↦ m + A z`, written as an
identity on every measurable target set. The integrand shows the source's
substitution `z=A⁻¹(x-m)` and Jacobian `|det(A⁻¹)|` explicitly. Integrability
and nonnegativity on the relevant preimage are explicit change-of-variable
hypotheses. -/
theorem affine_map_withDensity_apply
    (m : E) (A : E ≃L[ℝ] E)
    (g : E → ℝ) (s : Set E) (hs : MeasurableSet s)
    (hg_nonneg : ∀ᵐ z ∂volume,
      z ∈ (affineDensityHomeomorph m A).toMeasurableEquiv.symm '' s → 0 ≤ g z)
    (hg_integrable : IntegrableOn g
      ((affineDensityHomeomorph m A).toMeasurableEquiv.symm '' s) volume) :
    (volume.withDensity (fun z => ENNReal.ofReal (g z))).map
        (affineDensityHomeomorph m A).toMeasurableEquiv s =
      ENNReal.ofReal (∫ x in s,
        |(A.symm.toContinuousLinearMap).det| *
          g (A.symm (x - m)) ∂volume) := by
  let F : E ≃ᵐ E := (affineDensityHomeomorph m A).toMeasurableEquiv
  let FInv : E ≃ᵐ E := F.symm
  have hInv : (FInv : E → E) = fun x => A.symm (x - m) := by
    funext x
    simp [FInv, F, affineDensityHomeomorph, Homeomorph.addLeft]
    abel
  have hderiv (x : E) :
      HasFDerivWithinAt (FInv : E → E)
        A.symm.toContinuousLinearMap s x := by
    rw [hInv]
    have hsub : HasFDerivAt (fun y : E => y - m)
        (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const m
    have hcomp := (A.symm.toContinuousLinearMap.hasFDerivAt).comp x hsub
    have hlin : HasFDerivAt (fun y : E => A.symm (y - m))
        A.symm.toContinuousLinearMap x := by
      convert hcomp using 1
      · rfl
      · ext v
        simp
    exact hlin.hasFDerivWithinAt
  simpa [F, FInv, hInv] using
    (FInv.withDensity_ofReal_map_symm_apply_eq_integral_abs_det_fderiv_mul
      volume hs hg_nonneg hg_integrable (fun x _ => hderiv x))

end ProSto.Gaussian
