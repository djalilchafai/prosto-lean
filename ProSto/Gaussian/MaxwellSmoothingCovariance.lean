import ProSto.Gaussian.MaxwellSmoothingMomentRecovery
import Mathlib.Probability.Moments.Covariance

/-!
# Covariance of the regularized Maxwell variable

Source: `ch-gaussiennes.tex:435–440`. For `Xε=X+εZ`, the proof expands each
coordinate covariance. Independence makes both cross-covariances vanish;
the remaining terms give `Kε = K + ε² I` when `Z` has identity covariance.
The present result proves this matrix identity directly from the coordinate
covariance expansion. It assumes L² and independence explicitly; it does not
infer smoothness or Gaussianity of the regularized law.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The covariance matrix of a finite-dimensional random vector. -/
noncomputable def maxwellCovarianceMatrix {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    (X : Ω → (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => cov[(fun ω => X ω i), (fun ω => X ω j); μ]

/-- For independent vectors, the covariance matrix of their sum with a scalar
coefficient is the sum of the covariance matrices with the coefficient
squared. The proof expands the scalar coordinate covariances and cancels the
cross terms using independence. -/
theorem maxwell_covarianceMatrix_add_independent
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ]
    (X Z : Ω → (Fin n → ℝ)) (ε : ℝ)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hZ : ∀ i, MemLp (fun ω => Z ω i) 2 μ)
    (hIndependent : X ⟂ᵢ[μ] Z) :
  maxwellCovarianceMatrix (μ := μ) (fun ω => X ω + ε • Z ω) =
      maxwellCovarianceMatrix (μ := μ) X +
        ε ^ 2 • maxwellCovarianceMatrix (μ := μ) Z := by
  classical
  ext i j
  let Xi : Ω → ℝ := fun ω => X ω i
  let Zi : Ω → ℝ := fun ω => Z ω i
  let Xj : Ω → ℝ := fun ω => X ω j
  let Zj : Ω → ℝ := fun ω => Z ω j
  have hXi : MemLp Xi 2 μ := hX i
  have hZi : MemLp Zi 2 μ := hZ i
  have hXj : MemLp Xj 2 μ := hX j
  have hZj : MemLp Zj 2 μ := hZ j
  have hEzi : MemLp (fun ω => ε • Zi ω) 2 μ := hZi.const_smul ε
  have hEzj : MemLp (fun ω => ε • Zj ω) 2 μ := hZj.const_smul ε
  have hIndXY : Xi ⟂ᵢ[μ] Zj := by
    exact hIndependent.comp (measurable_pi_apply i) (measurable_pi_apply j)
  have hIndZY : Zi ⟂ᵢ[μ] Xj := by
    exact hIndependent.symm.comp (measurable_pi_apply i) (measurable_pi_apply j)
  have hCross₁ : cov[Xi, Zj; μ] = 0 := hIndXY.covariance_eq_zero hXi hZj
  have hCross₂ : cov[Zi, Xj; μ] = 0 := hIndZY.covariance_eq_zero hZi hXj
  have hCross₃ : cov[Xi, fun ω => ε • Zj ω; μ] = 0 := by
    change cov[Xi, ε • Zj; μ] = 0
    rw [covariance_smul_right, hCross₁]
    simp
  have hCross₄ : cov[fun ω => ε • Zi ω, Xj; μ] = 0 := by
    change cov[ε • Zi, Xj; μ] = 0
    rw [covariance_smul_left, hCross₂]
    simp
  have hScale :
      cov[fun ω => ε • Zi ω, fun ω => ε • Zj ω; μ] =
        ε ^ 2 * cov[Zi, Zj; μ] := by
    change cov[ε • Zi, ε • Zj; μ] = _
    rw [covariance_smul_left, covariance_smul_right]
    ring
  have hExpanded :
      cov[Xi + (fun ω => ε • Zi ω), Xj + (fun ω => ε • Zj ω); μ] =
        cov[Xi, Xj; μ] + ε ^ 2 * cov[Zi, Zj; μ] := by
    rw [covariance_add_right (hXi.add hEzi) hXj hEzj,
      covariance_add_left hXi hEzi hXj,
      covariance_add_left hXi hEzi hEzj,
      hCross₃, hCross₄, hScale]
    ring
  change cov[(fun ω => X ω i) + (fun ω => ε * Z ω i),
    (fun ω => X ω j) + (fun ω => ε * Z ω j); μ] =
      cov[(fun ω => X ω i), (fun ω => X ω j); μ] +
        ε ^ 2 * cov[(fun ω => Z ω i), (fun ω => Z ω j); μ]
  simpa [Xi, Zi, Xj, Zj] using hExpanded

/-- The covariance of the source's regularized variable is `K+ε²I` once the
standard noise has identity covariance. The exact smoothing identity and the
noise covariance are explicit interfaces, while the cross terms are derived
from independence by `maxwell_covarianceMatrix_add_independent`. -/
theorem maxwell_smoothing_covariance_eq_add_noise
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ]
    (X Z Xε : Ω → (Fin n → ℝ)) (ε : ℝ)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hZ : ∀ i, MemLp (fun ω => Z ω i) 2 μ)
    (hIndependent : X ⟂ᵢ[μ] Z)
    (hNoiseCovariance : maxwellCovarianceMatrix (μ := μ) Z = 1)
    (hSmooth : ∀ ω, Xε ω = X ω + ε • Z ω) :
    maxwellCovarianceMatrix (μ := μ) Xε =
      maxwellCovarianceMatrix (μ := μ) X + ε ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hFunction : Xε = fun ω => X ω + ε • Z ω := funext hSmooth
  rw [hFunction]
  rw [maxwell_covarianceMatrix_add_independent X Z ε hX hZ hIndependent,
    hNoiseCovariance]

end ProSto.Gaussian
