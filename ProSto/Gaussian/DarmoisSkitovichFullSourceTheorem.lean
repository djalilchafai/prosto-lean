import ProSto.Gaussian.DarmoisSkitovichEuclideanGroups
import ProSto.Gaussian.DarmoisSkitovichGroupDecomposition
import ProSto.Gaussian.MarcinkiewiczGaussianLocalModulusCharacterization

/-! The full unrestricted Darmois–Skitovich assertion printed in
`ch-gaussiennes.tex:393–399`, on the original probability space.
Only independent coordinates and independence of the two actual linear
forms are assumed. Each coordinate with nonzero coefficient product is
Gaussian, allowing degeneracy, arbitrary means, zero/repeated coefficients,
and dimensions zero and one. No moment, density, nonvanishing or analytic
characterization hypothesis is added to the source premises. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_full_source {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) :
    ∀ i, a i*b i ≠ 0 → HasGaussianLaw (X i) P := by
  classical
  intro i hcoeff
  have hs : i ∈ darmoisSkitovichCommonSupport a b :=
    (darmoisSkitovich_common_support_mem a b i).mpr hcoeff
  let r : DarmoisSkitovichRatioIndex a b :=
    ⟨a i/b i,darmoisSkitovich_ratio_mem a b i hs⟩
  have hmr := darmoisSkitovichGroupVariable_aemeasurable P a b X hm (r:ℝ)
  letI : IsProbabilityMeasure (P.map (darmoisSkitovichGroupVariable a b X r)) :=
    (Measure.isProbabilityMeasure_map_iff hmr).mpr inferInstance
  have hpoly := darmoisSkitovich_actual_group_log_polynomial P X hm hi a b hab r
  letI : IsGaussian (P.map (darmoisSkitovichGroupVariable a b X r)) :=
    marcinkiewiczGaussian_local_logModulus_polynomial_exists _ hpoly
  have hG : HasGaussianLaw (darmoisSkitovichGroupVariable a b X r) P :=
    IsGaussian.hasGaussianLaw hmr
  apply darmoisSkitovich_coordinate_of_gaussian_group P X hm hi a b r i ?_ hG
  exact Finset.mem_filter.mpr ⟨hs,rfl⟩

theorem darmoisSkitovich_original_vector_full_source {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (hm : AEMeasurable X P)
    (hi : iIndepFun (fun i ω => X ω i) P)
    (a b : EuclideanSpace ℝ (Fin n))
    (hab : IndepFun (fun ω => inner ℝ (X ω) a) (fun ω => inner ℝ (X ω) b) P) :
    ∀ i : Fin n, a i*b i ≠ 0 → HasGaussianLaw (fun ω => X ω i) P := by
  apply darmoisSkitovich_full_source P (fun i ω => X ω i)
    (fun i => darmoisSkitovich_euclidean_coordinate_aemeasurable P n X hm i)
    hi (fun i => a i) (fun i => b i)
  simpa only [darmoisSkitovich_euclidean_linear_form] using hab

theorem darmoisSkitovich_original_vector_gaussian_law {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (hm : AEMeasurable X P)
    (hi : iIndepFun (fun i ω => X ω i) P)
    (a b : EuclideanSpace ℝ (Fin n))
    (hab : IndepFun (fun ω => inner ℝ (X ω) a) (fun ω => inner ℝ (X ω) b) P)
    (i : Fin n) (hcoeff : a i*b i ≠ 0) :
    P.map (fun ω => X ω i) = gaussianReal
      (∫ ω, X ω i ∂P) (Var[fun ω => X ω i; P]).toNNReal :=
  (darmoisSkitovich_original_vector_full_source P n X hm hi a b hab i hcoeff).map_eq_gaussianReal

end ProSto.Gaussian
