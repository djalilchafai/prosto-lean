import Mathlib

/-!
# Gaussianity under affine transformations

Source: `ch-gaussiennes.tex`, theorem `vgcov`, part (i), and proof lines
203–204. The source checks every scalar product of the transformed vector:
`⟪t, m' + A X⟫ = ⟪t, m'⟫ + ⟪Aᵀ t, X⟫`.

Mathlib's `IsGaussian` uses the corresponding characterization by continuous
linear functionals. The proof below follows that route: it evaluates the image
law under an arbitrary scalar functional, composes that functional with `A`,
and translates the resulting one-dimensional Gaussian law by the scalar
`L b`.

This theorem establishes that the affine image has a Gaussian law. The source's
explicit mean and covariance parameters are a further identification and are
not asserted here.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- An affine transformation of a Gaussian random vector is Gaussian.

This is the Gaussianity step in `ch-gaussiennes.tex`, theorem `vgcov` (i),
proved there by testing every scalar product of `b + A X`. -/
theorem affine_image_hasGaussianLaw
    {Ω E F : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {X : Ω → E}
    (hX : HasGaussianLaw X P)
    (A : E →L[ℝ] F) (b : F) :
    HasGaussianLaw (fun ω => b + A (X ω)) P := by
  let Y : Ω → F := fun ω => b + A (X ω)
  have hY : AEMeasurable Y P :=
    (by fun_prop : Measurable (fun x : E => b + A x)).comp_aemeasurable
      hX.aemeasurable
  refine ⟨hY, ?_⟩
  · apply isGaussian_of_map_eq_gaussianReal
    intro L
    let Z : Ω → ℝ := fun ω => L (A (X ω))
    have hZ : HasGaussianLaw Z P := hX.map (L.comp A)
    refine ⟨P[Z] + L b, (Var[Z; P]).toNNReal, ?_⟩
    calc
      (P.map Y).map L = P.map (fun ω => L (Y ω)) := by
        exact AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY
      _ = P.map (fun ω => L b + Z ω) := by
        congr 1
        funext ω
        simp [Y, Z, map_add]
      _ = (P.map Z).map (fun z : ℝ => L b + z) := by
        exact (AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          hZ.aemeasurable).symm
      _ = gaussianReal (P[Z] + L b) (Var[Z; P]).toNNReal := by
        rw [hZ.map_eq_gaussianReal, gaussianReal_map_const_add]

end ProSto.Gaussian
