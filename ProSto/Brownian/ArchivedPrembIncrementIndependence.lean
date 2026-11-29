import ProSto.Brownian.SourcePrembHilbertConstruction
import ProSto.Brownian.PreBrownianNormalProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Archived FIXME in French lines 1413–1417. Projecting two disjoint
increments onto a finite initial basis segment can destroy independence. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProSto.Brownian

/-- Starting with the Hilbert-basis ingredient from the source, construct a
basis whose first member is the unit constant function. In its first partial
sum, the two half-interval increments are the very same nondegenerate variable. -/
theorem archived_premb_partial_increment_counterexample
    (e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert) :
    let P := preBrownianNormalProduct
    let Z := fun ω : PreBrownianNormalSample => ω 0
    let u : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
    ∃ b : HilbertBasis ℕ ℝ SourcePreBrownianHilbert,
      b 0 = preBrownianUnitIndicator 1 ∧
      let W := fun (s : unitInterval) ω => ∑ n ∈ Finset.range 1,
        inner ℝ (preBrownianUnitIndicator s) (b n) * (ω : PreBrownianNormalSample) n
      let D := fun ω => W u ω - W 0 ω
      let E := fun ω => W 1 ω - W u ω
      (∀ ω, D ω = (1/2)*Z ω ∧ E ω = (1/2)*Z ω) ∧
        covariance D E P = 1/4 ∧ ¬ IndepFun D E P := by
  classical
  let v := preBrownianUnitIndicator 1
  have hv : ‖v‖ = 1 := by
    have hh := preBrownianUnitIndicator_inner 1 1
    change inner ℝ v v = min (1 : ℝ) 1 at hh
    rw [min_self, real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg v]
  let R := (ℝ ∙ (e 0-v))ᗮ.reflection
  have hR : R (e 0) = v := Submodule.reflection_sub ((e.orthonormal.1 0).trans hv.symm)
  let b := HilbertBasis.ofRepr (R.symm.trans e.repr)
  have hb : b 0 = v := by
    rw [← b.repr_symm_single]
    change R (e.repr.symm (lp.single 2 0 (1 : ℝ))) = v
    rw [e.repr_symm_single,hR]
  refine ⟨b,hb,?_⟩
  let Z := fun ω : PreBrownianNormalSample => ω 0
  let X := fun ω => (1/2 : ℝ)*Z ω
  have hW (s : unitInterval) (ω : PreBrownianNormalSample) :
      (∑ n ∈ Finset.range 1, inner ℝ (preBrownianUnitIndicator s) (b n)*ω n) = (s : ℝ)*Z ω := by
    simp only [Finset.sum_range_one,hb,v,preBrownianUnitIndicator_inner,Set.Icc.coe_one,
      min_eq_left s.2.2,Z]
  simp_rw [hW]
  have hcov : covariance X X preBrownianNormalProduct = 1/4 := by
    rw [covariance_self (show AEMeasurable X preBrownianNormalProduct from
      (measurable_const.mul (measurable_pi_apply 0)).aemeasurable)]
    change variance (fun ω => (1/2 : ℝ)*Z ω) preBrownianNormalProduct = 1/4
    rw [variance_const_mul,(preBrownianNormalProduct_law 0).variance_eq,variance_id_gaussianReal]
    norm_num
  have hno : ¬ IndepFun X X preBrownianNormalProduct := by
    intro hind
    have hm : MemLp X 2 preBrownianNormalProduct := (preBrownianNormalProduct_law 0).hasGaussianLaw.memLp_two.const_mul _
    exact (by norm_num : (1/4 : ℝ) ≠ 0) (hcov.symm.trans (hind.covariance_eq_zero hm hm))
  change (∀ ω, _ ∧ _) ∧ covariance _ _ preBrownianNormalProduct = 1/4 ∧ ¬ IndepFun _ _ preBrownianNormalProduct
  have h₂ : (fun ω : PreBrownianNormalSample => (1 : ℝ)*Z ω - (1/2)*Z ω) = X := by
    funext ω; dsimp [X]; ring
  have h₁ : (fun ω : PreBrownianNormalSample => (1/2 : ℝ)*Z ω - (0 : ℝ)*Z ω) = X := by simp [X]
  change (∀ ω, (1/2:ℝ)*Z ω - 0*Z ω = _ ∧ 1*Z ω-(1/2)*Z ω = _) ∧
    covariance (fun ω => (1/2:ℝ)*Z ω-0*Z ω) (fun ω => 1*Z ω-(1/2)*Z ω) _ = _ ∧
    ¬ IndepFun (fun ω => (1/2:ℝ)*Z ω-0*Z ω) (fun ω => 1*Z ω-(1/2)*Z ω) _
  rw [h₁,h₂]
  exact ⟨fun ω => ⟨congrFun h₁ ω,congrFun h₂ ω⟩,hcov,hno⟩

end ProSto.Brownian
