import ProSto.Markov.TransitionEstimatorMLEKernelGeometry

/-! Exact equivalence between nonnegative real row probabilities and the
ENNReal stochastic-kernel domain used for actual likelihoods. This connects
the convex/compact domain statements to the same optimizing kernels. -/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem transitionMLE_kernel_real_coordinates {E : Type*}
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) :
    (fun x y => (Q x y).toReal) ∈ transitionMLERealKernels E := by
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, fun x => ?_⟩
  have htop : (∑' y, Q x y) ≠ ⊤ := by rw [hQ]; simp
  have hs := ENNReal.summable_toReal htop
  have he : (∑' y, (Q x y).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top htop), hQ]
    simp
  simpa only [he] using hs.hasSum

theorem transitionMLE_real_coordinates_stochastic {E : Type*}
    (K : E → E → ℝ) (hK : K ∈ transitionMLERealKernels E) :
    ∀ x, (∑' y, ENNReal.ofReal (K x y)) = 1 := by
  intro x
  rw [← ENNReal.ofReal_tsum_of_nonneg (hK.1 x) (hK.2 x).summable, (hK.2 x).tsum_eq]
  simp

theorem transitionMLE_real_coordinates_inverse {E : Type*}
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) (x y : E) :
    ENNReal.ofReal (Q x y).toReal = Q x y :=
  ENNReal.ofReal_toReal (ENNReal.ne_top_of_tsum_ne_top (by rw [hQ]; simp) y)

end ProSto.Markov
