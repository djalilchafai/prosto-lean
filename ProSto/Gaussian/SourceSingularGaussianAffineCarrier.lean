import ProSto.Gaussian.GaussianSingularSupport
import Mathlib.Probability.HasLaw

/-! The affine carrier of a singular Gaussian vector, as in
`ch-gaussiennes.tex` lines 231–232 and 247–249. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- A Gaussian vector with singular covariance lies almost surely in the
proper affine subspace through its mean directed by the range of its covariance.
That subspace has Lebesgue measure zero and its complement has law zero. -/
theorem singular_gaussian_vector_affine_carrier
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) (hSing : ¬ IsUnit K)
    (hX : HasLaw X (multivariateGaussian m K) P) :
    let V := LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap
    let S := AffineSubspace.mk' m V
    S ≠ ⊤ ∧ volume (S : Set (EuclideanSpace ℝ (Fin n))) = 0 ∧ (∀ᵐ ω ∂P, X ω ∈ S) ∧
      P.map X (S : Set (EuclideanSpace ℝ (Fin n)))ᶜ = 0 ∧ P.map X ⟂ₘ volume := by
  let V := LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap
  let S := AffineSubspace.mk' m V
  obtain ⟨hV, hS, hNull, hMass, _⟩ := multivariateGaussian_singular_support m K hK hSing
  have hProper : S ≠ ⊤ := by
    intro hTop
    apply hV
    simpa only [S, AffineSubspace.direction_mk', AffineSubspace.direction_top] using
      congrArg AffineSubspace.direction hTop
  have hMeas : MeasurableSet (S : Set (EuclideanSpace ℝ (Fin n))) := hS
  have hVol : volume (S : Set (EuclideanSpace ℝ (Fin n))) = 0 := hNull
  have hFull : ∀ᵐ x ∂P.map X, x ∈ S := by
    rw [hX.map_eq]
    exact (mem_ae_iff_prob_eq_one hMeas).mpr hMass
  have hCompl : P.map X (S : Set (EuclideanSpace ℝ (Fin n)))ᶜ = 0 := mem_ae_iff.mp hFull
  exact ⟨hProper, hVol, (ae_map_iff hX.aemeasurable hMeas).mp hFull, hCompl,
    ⟨(S : Set (EuclideanSpace ℝ (Fin n)))ᶜ, hMeas.compl, hCompl, by simpa only [compl_compl] using hVol⟩⟩

end ProSto.Gaussian
