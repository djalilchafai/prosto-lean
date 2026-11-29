import ProSto.Gaussian.GaussianIsotropicCanonicalProduct
import ProSto.Gaussian.VgcovSourceIndependence

/-! The product and orthogonal-invariance characterization of the canonical
centered Gaussian law in `ch-gaussiennes.tex`, lines 373–375. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal MatrixOrder

namespace ProSto.Gaussian

/-- Maxwell's characterization for the actual observations. Their coordinates
are mutually independent and their law is invariant under every orthogonal
transformation exactly when they have a centered Gaussian law with a scalar
covariance matrix. -/
theorem maxwell_original_coordinates_iff_canonical_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : AEMeasurable X P) :
    (iIndepFun (fun i ω => X ω i) P ∧
      ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        P.map (fun ω => U (X ω)) = P.map X) ↔
      ∃ σ : ℝ, 0 ≤ σ ∧ HasLaw X (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
  let ν := P.map X
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hrot (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
      ν.map U = P.map (fun ω => U (X ω)) :=
    AEMeasurable.map_map_of_aemeasurable U.continuous.measurable.aemeasurable hX
  constructor
  · rintro ⟨hi, hu⟩
    let μ := fun i : Fin n => P.map (fun ω => X ω i)
    have hc (i : Fin n) : AEMeasurable (fun ω => X ω i) P :=
      (show Measurable (fun x : EuclideanSpace ℝ (Fin n) => x i) by fun_prop).comp_aemeasurable hX
    have hj := hi.hasLaw_pi (fun i => hasLaw_map (hc i))
    have he : ν = (Measure.pi μ).map (WithLp.toLp 2) :=
      ((hasLaw_map (show AEMeasurable (WithLp.toLp 2) (Measure.pi μ) by fun_prop)).comp hj).map_eq
    obtain ⟨σ, hs⟩ := (maxwell_characterization_sigma hn ν).mp
      ⟨⟨μ, fun i => (Measure.isProbabilityMeasure_map_iff (hc i)).mpr inferInstance, he⟩, fun U => (hrot U).trans (hu U)⟩
    refine ⟨σ, σ.property, hX, ?_⟩
    exact hs.trans (gaussianIsotropic_canonical_product n (σ ^ 2)).symm
  · rintro ⟨σ, hσ, hL⟩
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hc := vgcov_source_coordinate_equivalences X 0 ((σ ^ 2) • 1)
      (gaussianIsotropic_covariance_psd n v) hL
    refine ⟨hc.2.2.mpr (fun i j hij => by simp [Matrix.one_apply_ne hij]), ?_⟩
    intro U
    change P.map (fun ω => U (X ω)) = ν
    rw [← hrot, show ν = maxwellGaussianProductEuclidean n v from
      hL.map_eq.trans (gaussianIsotropic_canonical_product n v)]
    exact maxwell_gaussian_product_invariant n v U

/-- In measure form the independence condition refers to the coordinate
projections of the supplied law itself. The standard deviation may be zero. -/
theorem maxwell_law_iff_canonical_isotropic {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] :
    (iIndepFun (fun i (x : EuclideanSpace ℝ (Fin n)) => x i) μ ∧
      ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map U = μ) ↔
      ∃ σ : ℝ, 0 ≤ σ ∧ μ = multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hid (ν : Measure (EuclideanSpace ℝ (Fin n))) : HasLaw id ν μ ↔ μ = ν :=
    ⟨fun h => Measure.map_id.symm.trans h.map_eq, fun h => ⟨aemeasurable_id, Measure.map_id.trans h⟩⟩
  simpa only [id_eq, Measure.map_id, hid] using
    maxwell_original_coordinates_iff_canonical_law hn id (aemeasurable_id (μ := μ))

end ProSto.Gaussian
