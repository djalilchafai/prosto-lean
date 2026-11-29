import ProSto.Brownian.WienerIntegralPropertiesFullSourceTheorem

/-! Closed-indicator decomposition before and after applying the original integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

theorem source_wiener_orthonormal_basis_proof {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (e : HilbertBasis ℕ ℝ SourceWienerHilbert) (t : ℝ≥0) :
    let I := sourceWienerIntegral P B hB
    let X := sourceWienerVariable P B hB
    let g := sourceWienerClosedInterval 0 t
    let c := fun n => inner ℝ g (e n)
    Orthonormal ℝ (fun n => I (e n)) ∧ iIndepFun (fun n => X (e n)) P ∧
    (∀ n, HasLaw (X (e n)) (gaussianReal 0 1) P) ∧
    HasSum (fun n => c n • e n) g ∧
    (∀ n, c n = ∫ r in Ioc (0 : ℝ) t, (e n) r) ∧
    X g =ᵐ[P] B t ∧
    I g = I (∑' n, c n • e n) ∧ HasSum (fun n => c n • I (e n)) (I g) := by
  let I := sourceWienerIntegral P B hB
  let g := sourceWienerClosedInterval 0 t
  obtain ⟨hi,hl⟩ := sourceWienerBasis_iid P B hB e
  have H : HasSum (fun n => inner ℝ g (e n) • e n) g := by
    simpa only [e.repr_apply_apply, real_inner_comm (e _) g] using e.hasSum_repr g
  have hg : g = sourceWienerTimeVector t := sourceWienerClosedInterval_eq _ _
  have hlp : I g = sourceWienerBrownianLp P B hB t := by rw [hg]; exact sourceWienerIntegral_time P B hB t
  have hcoef (n : ℕ) : inner ℝ g (e n) = ∫ r in Ioc (0 : ℝ) t, (e n) r := by
    rw [hg, sourceWienerHilbert_time_inner]
  have hs : HasSum (fun n => inner ℝ g (e n) • I (e n)) (I g) := by
    simp only [hcoef, hlp]
    exact sourceWienerBasis_Brownian_hasSum P B hB e t
  exact ⟨e.orthonormal.comp_linearIsometry I, hi, hl, H, hcoef,
    by change (I g : Ω → ℝ) =ᵐ[P] B t; rw [hlp]; exact sourceWienerBrownianLp_ae P B hB t,
    congrArg I H.tsum_eq.symm, hs⟩

end ProSto.Brownian
