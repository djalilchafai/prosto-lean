import ProSto.Brownian.WienerIntegralFiniteGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The arbitrary-family independence clause of `winint`, including the
reverse implication and zero integrands. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem sourceWienerVariable_iIndepFun_iff {ι : Type*} (f : ι → SourceWienerHilbert) :
    iIndepFun (fun i => sourceWienerVariable P B hB (f i)) P ↔
      ∀ i j, i ≠ j → inner ℝ (f i) (f j) = 0 := by
  classical
  constructor
  · intro h i j hij
    rw [← sourceWienerVariable_covariance P B hB]
    exact (h.indepFun hij).covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  · intro h
    apply iIndepFun_iff_finset.mpr
    intro s
    apply (sourceWienerVariable_finite_gaussian P B hB (fun i : s => f i)).iIndepFun_of_covariance_eq_zero
    intro i j hij
    rw [sourceWienerVariable_covariance P B hB]
    exact h i j (fun he => hij (Subtype.ext he))

theorem sourceWienerVariable_indepFun_iff (f g : SourceWienerHilbert) :
    IndepFun (sourceWienerVariable P B hB f) (sourceWienerVariable P B hB g) P ↔
      inner ℝ f g = 0 := by
  constructor
  · intro h
    rw [← sourceWienerVariable_covariance P B hB]
    exact h.covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  · intro h
    have hg := sourceWienerVariable_finite_gaussian P B hB (fun b : Bool => if b then f else g)
    have hi := (sourceWienerVariable_iIndepFun_iff P B hB (fun b : Bool => if b then f else g)).mpr
      (by intro i j hij; cases i <;> cases j <;> simp_all [real_inner_comm])
    exact hi.indepFun (by decide : true ≠ false)

end ProSto.Brownian
