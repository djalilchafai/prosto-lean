import ProSto.Gaussian.CochranSourceTheorem

/-! The three conclusions of Cochran's theorem in `ch-gaussiennes.tex`,
lines 317–324, for an internal orthogonal direct sum. -/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace ProSto.Gaussian

/-- For an orthogonal internal direct sum, the projections of the supplied
isotropic Gaussian vector have the joint product of the stated Gaussian laws.
Their centered, standardized squared norms have the chi-square laws of the
respective dimensions. -/
theorem cochran_internal_direct_sum_projected_laws
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n r : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (m : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (V : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hD : DirectSum.IsInternal V) (hO : Pairwise fun i j => V i ⟂ V j) :
    let proj := fun k => (V k).starProjection
    let law := fun k => multivariateGaussian (proj k m)
      (σ ^ 2 • (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (proj k))
    iIndepFun (fun k ω => proj k (Z ω)) P ∧
      HasLaw (fun ω k => proj k (Z ω)) (Measure.pi law) P ∧
      (∀ k, HasLaw (fun ω => proj k (Z ω)) (law k) P) ∧
      ∀ k, HasLaw (fun ω => ‖proj k (Z ω - m)‖ ^ 2 / σ ^ 2)
        (chiSquareLaw (Module.finrank ℝ (V k))) P := by
  let μ := multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hId : HasLaw id μ μ := ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨hi, hmarg, hnorm⟩ := cochran_full_source_theorem μ id measurable_id
    m σ hσ hId V (OrthogonalFamily.of_pairwise hO) (hD.submodule_iSup_eq_top)
  have := hZ.isProbabilityMeasure
  have hj := (hi.hasLaw_pi hmarg).comp hZ
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi (fun k => (hmarg k).comp hZ)).mpr hj,
    hj, fun k => (hmarg k).comp hZ, fun k => (hnorm k).comp hZ⟩

end ProSto.Gaussian
