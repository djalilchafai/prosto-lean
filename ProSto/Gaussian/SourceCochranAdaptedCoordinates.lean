import ProSto.Gaussian.CochranAffineStandardization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Reduction to standard Gaussian coordinates adapted to the entire
orthogonal decomposition, French lines 327–331. -/
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
namespace ProSto.Gaussian

theorem source_cochran_adapted_coordinates {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n r : ℕ} (Z : Ω → EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (hσ : 0 < σ) (hZ : HasLaw Z (multivariateGaussian m (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (V : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hD : DirectSum.IsInternal V)
    (hO : Pairwise fun i j => V i ⟂ V j) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (block : Fin n → Fin r),
      (∀ k, V k = Submodule.span ℝ (Set.range (fun j : {j // block j = k} => b j.val))) ∧
      (∀ j, b.repr (b j) = EuclideanSpace.single j 1) ∧
      HasLaw (fun ω => b.repr (σ⁻¹ • (Z ω - m))) (stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
  classical
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let orth := OrthogonalFamily.of_pairwise hO
  let b := hD.subordinateOrthonormalBasis hn orth
  let block := fun j : Fin n => hD.subordinateOrthonormalBasisIndex hn j orth
  refine ⟨b,block,?_,?_,?_⟩
  · intro k
    let v := fun j : {j // block j = k} => b j.val
    have hsub : Submodule.span ℝ (Set.range v) ≤ V k := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact j.prop ▸ hD.subordinateOrthonormalBasis_subordinate hn j.val orth
    symm
    apply Submodule.eq_of_le_of_finrank_le hsub
    have hli : LinearIndependent ℝ v := b.toBasis.linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card hli]
    simpa [block,Fintype.card_subtype] using (hD.card_filter_subordinateOrthonormalBasisIndex_eq hn orth k).symm.le
  · intro j
    exact b.repr_self j
  · let μ := multivariateGaussian m (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    have hstd : HasLaw (fun x => σ⁻¹ • (x-m)) (stdGaussian (EuclideanSpace ℝ (Fin n))) μ :=
      ⟨(by fun_prop : Measurable (fun x => σ⁻¹ • (x-m))).aemeasurable,
        multivariateGaussian_isotropic_standardize m σ hσ⟩
    have hrot : HasLaw b.repr (stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ⟨b.repr.continuous.measurable.aemeasurable,stdGaussian_map b.repr⟩
    exact hrot.fun_comp (hstd.fun_comp hZ)

end ProSto.Gaussian
