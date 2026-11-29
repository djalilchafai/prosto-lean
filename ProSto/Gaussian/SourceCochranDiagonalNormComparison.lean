import ProSto.Gaussian.CochranProjectionSpectralDiagonalization
import Mathlib.Probability.HasLaw

/-! The orthogonal change of basis and squared-norm comparison in the proof
of Cochran's theorem, `ch-gaussiennes.tex`, lines 337–341. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Projection onto the first d coordinates in a d+q dimensional space. -/
noncomputable def cochranPrefixProjection (d q : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + q))) : EuclideanSpace ℝ (Fin (d + q)) :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm
  e.symm (cochranDiagonalProjection (d := d) (q := q) (e x))

/-- Any supplied orthogonal change of coordinates conjugating the actual
projection to the prefix diagonal gives the pointwise and distributional
norm comparisons. -/
theorem cochran_norm_comparison_of_diagonalizing_isometry
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (d q : ℕ)
    {Z : Ω → EuclideanSpace ℝ (Fin (d + q))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (d + q))))
    (O : EuclideanSpace ℝ (Fin (d + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + q)))
    (hP : ∀ x, V.starProjection x = O.symm (cochranPrefixProjection d q (O x))) :
      P.map (fun ω => O (Z ω)) = P.map Z ∧
      (∀ ω, ‖V.starProjection (Z ω)‖ ^ 2 = ‖cochranPrefixProjection d q (O (Z ω))‖ ^ 2) ∧
      P.map (fun ω => ‖V.starProjection (Z ω)‖ ^ 2) =
        P.map (fun ω => ‖cochranPrefixProjection d q (Z ω)‖ ^ 2) ∧
      HasLaw (fun ω => ‖cochranPrefixProjection d q (Z ω)‖ ^ 2) (chiSquareLaw d) P := by
  have hn (x) : ‖V.starProjection x‖ ^ 2 = ‖cochranPrefixProjection d q (O x)‖ ^ 2 := by
    rw [hP, O.symm.norm_map]
  rw [multivariateGaussian_zero_one] at hZ
  have hO : HasLaw (fun ω => O (Z ω)) (stdGaussian _) P :=
    (show HasLaw O (stdGaussian _) (stdGaussian _) from ⟨by fun_prop, stdGaussian_map O⟩).comp hZ
  have hm : Measurable (fun x => ‖cochranPrefixProjection d q x‖ ^ 2) := by
    have he (x) : ‖cochranPrefixProjection d q x‖ ^ 2 = ‖V.starProjection (O.symm x)‖ ^ 2 :=
      by simpa only [O.apply_symm_apply] using (hn (O.symm x)).symm
    simp_rw [he]; fun_prop
  have hdiag : HasLaw (fun x => ‖cochranPrefixProjection d q x‖ ^ 2)
      (chiSquareLaw d) (stdGaussian _) := ⟨hm.aemeasurable,
    cochran_diagonalFinPrefixProjection_squaredNorm_law d q⟩
  refine ⟨hO.map_eq.trans hZ.map_eq.symm, fun ω => hn (Z ω), ?_, hdiag.comp hZ⟩
  simp_rw [hn]
  exact (hdiag.comp hO).map_eq.trans (hdiag.comp hZ).map_eq.symm

/-- For the actual subspace and Gaussian observation, choose an orthogonal
diagonalizing change of coordinates. Its rotation preserves the input law,
the rotated diagonal norm equals the original projected norm pointwise, and
the two unrotated norms have the same chi-square law. -/
theorem cochran_diagonal_projection_norm_comparison
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (d q : ℕ)
    {Z : Ω → EuclideanSpace ℝ (Fin (d + q))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (d + q)))) (hd : Module.finrank ℝ V = d) :
    ∃ O : EuclideanSpace ℝ (Fin (d + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + q)),
      (∀ x, V.starProjection x = O.symm (cochranPrefixProjection d q (O x))) ∧
      P.map (fun ω => O (Z ω)) = P.map Z ∧
      (∀ ω, ‖V.starProjection (Z ω)‖ ^ 2 = ‖cochranPrefixProjection d q (O (Z ω))‖ ^ 2) ∧
      P.map (fun ω => ‖V.starProjection (Z ω)‖ ^ 2) =
        P.map (fun ω => ‖cochranPrefixProjection d q (Z ω)‖ ^ 2) ∧
      HasLaw (fun ω => ‖cochranPrefixProjection d q (Z ω)‖ ^ 2) (chiSquareLaw d) P := by
  have hs : V.starProjection.adjoint = V.starProjection := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    exact Submodule.inner_starProjection_left_eq_right V
  have hi : V.starProjection.comp V.starProjection = V.starProjection := by
    exact V.isIdempotentElem_starProjection
  have hr : Module.finrank ℝ (LinearMap.range V.starProjection.toLinearMap) = d := by
    rwa [Submodule.range_starProjection]
  obtain ⟨O, D, hconj, hD⟩ := cochran_projection_spectral_diagonalization d q V.starProjection hs hi hr
  have hprefix : ⇑D = cochranPrefixProjection d q := funext hD
  have hP (x) : V.starProjection x = O.symm (cochranPrefixProjection d q (O x)) := by
    rw [← hprefix, hconj x]
  exact ⟨O, hP, cochran_norm_comparison_of_diagonalizing_isometry d q hZ V O hP⟩

end ProSto.Gaussian
