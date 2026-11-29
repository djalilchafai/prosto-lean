import ProSto.Gaussian.RademacherSourceRemarks
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-! The dimension-one product and orthogonal-invariance bridge for the
actual Rademacher counterexample, `ch-gaussiennes.tex:381–386`. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

def rademacherSourceRealEuclidean : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

def rademacherSourceEuclideanLaw (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (rademacherSourceLaw σ).map rademacherSourceRealEuclidean

instance rademacherSourceEuclideanLaw_probability (σ : ℝ) :
    IsProbabilityMeasure (rademacherSourceEuclideanLaw σ) := by
  unfold rademacherSourceEuclideanLaw
  infer_instance

theorem euclideanOne_scalar_product (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.map rademacherSourceRealEuclidean =
      (Measure.pi (fun _ : Fin 1 => μ)).map (WithLp.toLp 2) := by
  have he := (measurePreserving_piUnique (fun _ : Fin 1 => μ)).map_eq
  conv_lhs => rw [← he]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext v
  ext i
  calc
    _ = v default := OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) _ i
    _ = v i := congrArg v (Subsingleton.elim default i)

theorem euclideanOne_measure_product (ν : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure ν] :
    ∃ μ : Fin 1 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧
      ν = (Measure.pi μ).map (WithLp.toLp 2) := by
  let μ := ν.map (fun x => x 0)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  refine ⟨fun _ => μ,fun _ => inferInstance, ?_⟩
  rw [← euclideanOne_scalar_product μ]
  dsimp [μ]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have he : rademacherSourceRealEuclidean ∘ (fun x : EuclideanSpace ℝ (Fin 1) => x 0) = id := by
    funext x
    ext i
    calc
      _ = x 0 := OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) _ i
      _ = x i := congrArg (fun j => x j) (Subsingleton.elim 0 i)
  rw [he,Measure.map_id]

theorem rademacherSourceEuclideanLaw_product (σ : ℝ) :
    rademacherSourceEuclideanLaw σ =
      (Measure.pi (fun _ : Fin 1 => rademacherSourceLaw σ)).map (WithLp.toLp 2) :=
  euclideanOne_scalar_product (rademacherSourceLaw σ)

theorem rademacherSourceEuclideanLaw_invariant (σ : ℝ)
    (U : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    (rademacherSourceEuclideanLaw σ).map U = rademacherSourceEuclideanLaw σ := by
  let e := rademacherSourceRealEuclidean
  let V : ℝ ≃ₗᵢ[ℝ] ℝ := (e.trans U).trans e.symm
  have hc : U ∘ e = e ∘ V := by funext x; simp [V]
  change ((rademacherSourceLaw σ).map e).map U = (rademacherSourceLaw σ).map e
  rw [Measure.map_map (by fun_prop) (by fun_prop),hc,
    ← Measure.map_map (by fun_prop) (by fun_prop),rademacherSourceLaw_real_isometry_invariant]

theorem rademacherSourceEuclideanLaw_coordinate (σ : ℝ) (i : Fin 1) :
    (rademacherSourceEuclideanLaw σ).map (fun x => x i) = rademacherSourceLaw σ := by
  unfold rademacherSourceEuclideanLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : EuclideanSpace ℝ (Fin 1) => x i) ∘
      rademacherSourceRealEuclidean = id := by
    funext x
    exact OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) x i
  rw [he,Measure.map_id]

theorem rademacherSourceEuclideanLaw_coordinate_moments (σ : ℝ) (i : Fin 1) :
    (∫ x, x i ∂rademacherSourceEuclideanLaw σ) = 0 ∧
    (∫ x, (x i)^2 ∂rademacherSourceEuclideanLaw σ) = σ^2 := by
  have hl : HasLaw (fun x : EuclideanSpace ℝ (Fin 1) => x i)
      (rademacherSourceLaw σ) (rademacherSourceEuclideanLaw σ) :=
    ⟨by fun_prop,rademacherSourceEuclideanLaw_coordinate σ i⟩
  exact ⟨hl.integral_eq.trans (rademacherSourceLaw_mean σ),
    (hl.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans
      (rademacherSourceLaw_second_moment σ)⟩

theorem rademacherSourceEuclideanLaw_zero :
    rademacherSourceEuclideanLaw 0 = Measure.dirac 0 := by
  simp [rademacherSourceEuclideanLaw,rademacherSourceLaw_zero]

theorem rademacherSourceEuclideanLaw_not_gaussian (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ IsGaussian (rademacherSourceEuclideanLaw σ) := by
  intro hg
  letI := hg
  have hc : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (rademacherSourceEuclideanLaw σ) :=
    (IsGaussian.hasGaussianLaw_id (μ := rademacherSourceEuclideanLaw σ)).map_fun
      (EuclideanSpace.proj 0)
  have hi := hc.isGaussian_map
  rw [rademacherSourceEuclideanLaw_coordinate] at hi
  exact rademacherSourceLaw_not_gaussian σ hσ hi

theorem maxwell_dimension_one_source_counterexample (σ : ℝ) (hσ : σ ≠ 0) :
    (∃ μ : Fin 1 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧
      rademacherSourceEuclideanLaw σ = (Measure.pi μ).map (WithLp.toLp 2)) ∧
    (∀ U : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1),
      (rademacherSourceEuclideanLaw σ).map U = rademacherSourceEuclideanLaw σ) ∧
    ¬ IsGaussian (rademacherSourceEuclideanLaw σ) := by
  exact ⟨⟨fun _ => rademacherSourceLaw σ,fun _ => inferInstance,
    rademacherSourceEuclideanLaw_product σ⟩,
    rademacherSourceEuclideanLaw_invariant σ,rademacherSourceEuclideanLaw_not_gaussian σ hσ⟩

end ProSto.Gaussian
