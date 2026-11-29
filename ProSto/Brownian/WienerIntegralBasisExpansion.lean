import ProSto.Brownian.WienerIntegralOrthogonality
import ProSto.Brownian.WienerIntegralInnerIdentity

/-! Printed Hilbert-basis expansion of the original Brownian coordinates. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem sourceWienerBasis_iid (e : HilbertBasis ℕ ℝ SourceWienerHilbert) :
    iIndepFun (fun n => sourceWienerVariable P B hB (e n)) P ∧
    ∀ n,HasLaw (sourceWienerVariable P B hB (e n)) (gaussianReal 0 1) P := by
  refine ⟨(sourceWienerVariable_iIndepFun_iff P B hB e).mpr ?_,?_⟩
  · intro i j hij
    exact e.orthonormal.inner_eq_zero hij
  · intro n
    simpa only [e.orthonormal.nnnorm_eq_one,one_pow] using sourceWienerVariable_law P B hB (e n)

theorem sourceWienerBasis_Brownian_hasSum (e : HilbertBasis ℕ ℝ SourceWienerHilbert) (t : ℝ≥0) :
    HasSum (fun n => (∫ x in Ioc (0 : ℝ) t,(e n) x) • sourceWienerIntegral P B hB (e n))
      (sourceWienerBrownianLp P B hB t) := by
  have h := (e.hasSum_repr (sourceWienerTimeVector t)).mapL (sourceWienerIntegral P B hB).toContinuousLinearMap
  change HasSum (fun n => sourceWienerIntegral P B hB (e.repr (sourceWienerTimeVector t) n • e n))
    (sourceWienerIntegral P B hB (sourceWienerTimeVector t)) at h
  rw [sourceWienerIntegral_time] at h
  simpa only [map_smul,HilbertBasis.repr_apply_apply,
    real_inner_comm,sourceWienerHilbert_time_inner] using h

end ProSto.Brownian
