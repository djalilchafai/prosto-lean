import ProSto.Gaussian.CochranProjectionChiSquareLaw
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Reindexing a rank-`d` projection in `Fin n` coordinates

This adapter lets the source spectral/chi-square theorem, stated on
`Fin (d+q)`, apply to a projection on a common `Fin n` ambient space. The
dimension equality is explicit and the coordinate change is an isometry.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The standard-Gaussian squared-norm law is invariant under an explicit
coordinate isometry from the source `Fin (d+q)` model to `Fin n`. -/
theorem cochran_standard_projection_squaredNorm_law_of_finCongr
    (d q n : ℕ) (hsize : d + q = n)
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hself : P.adjoint = P)
    (hidempotent : P.comp P = P)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = d) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x => ‖P x‖ ^ 2) = chiSquareLaw d := by
  let E₀ := EuclideanSpace ℝ (Fin (d + q))
  let E₁ := EuclideanSpace ℝ (Fin n)
  let e : E₀ ≃ₗᵢ[ℝ] E₁ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hsize)
  let U : E₁ ≃ₗ[ℝ] E₀ := e.symm.toLinearEquiv
  let Q : E₀ →L[ℝ] E₀ :=
    e.symm.toContinuousLinearMap.comp (P.comp e.toContinuousLinearMap)
  have hQself : Q.adjoint = Q := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff Q Q).2
    intro x y
    change inner ℝ (e.symm (P (e x))) y =
      inner ℝ x (e.symm (P (e y)))
    calc
      inner ℝ (e.symm (P (e x))) y =
          inner ℝ (e.symm (P (e x))) (e.symm (e y)) := by
        rw [e.symm_apply_apply]
      _ = inner ℝ (P (e x)) (e y) := e.symm.inner_map_map _ _
      _ = inner ℝ (P.adjoint (e x)) (e y) := by rw [hself]
      _ = inner ℝ (e x) (P (e y)) :=
        ContinuousLinearMap.adjoint_inner_left P (e y) (e x)
      _ = inner ℝ x (e.symm (P (e y))) := by
        calc
          inner ℝ (e x) (P (e y)) =
              inner ℝ (e x) (e (e.symm (P (e y)))) := by
                rw [e.apply_symm_apply]
          _ = inner ℝ x (e.symm (P (e y))) := e.inner_map_map x _
  have hQidem : Q.comp Q = Q := by
    apply ContinuousLinearMap.ext
    intro x
    change e.symm (P (P (e x))) = e.symm (P (e x))
    rw [show P (P (e x)) = (P.comp P) (e x) by rfl, hidempotent]
  have hQrange : Q.toLinearMap.range = Submodule.map U.toLinearMap P.toLinearMap.range := by
    rw [show Q.toLinearMap = U.toLinearMap.comp
        (P.toLinearMap.comp e.toLinearEquiv.toLinearMap) by
      ext x
      rfl]
    rw [LinearMap.range_comp, LinearMap.range_comp]
    simp [U]
  have hQrank : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = d := by
    rw [hQrange]
    rw [U.finrank_map_eq, hrank]
  have hSource := cochran_orthogonal_projection_squaredNorm_law d q Q hQself hQidem hQrank
  have hStd : (stdGaussian E₀).map e = stdGaussian E₁ := stdGaussian_map e
  have hFun : (fun x : E₀ => ‖P (e x)‖ ^ 2) =
      (fun x => ‖Q x‖ ^ 2) := by
    funext x
    simp [Q, e.symm.norm_map]
  calc
    (stdGaussian E₁).map (fun x => ‖P x‖ ^ 2) =
        ((stdGaussian E₀).map e).map (fun x => ‖P x‖ ^ 2) := by rw [hStd]
    _ = (stdGaussian E₀).map (fun x => ‖P (e x)‖ ^ 2) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (stdGaussian E₀).map (fun x => ‖Q x‖ ^ 2) := by rw [hFun]
    _ = chiSquareLaw d := hSource

end ProSto.Gaussian
