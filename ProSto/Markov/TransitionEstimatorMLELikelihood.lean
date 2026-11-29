import ProSto.Markov.TransitionEstimatorMLECounts
import ProSto.Markov.TransitionEstimatorMLECategorical
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! Actual finite-path maximum likelihood over all countable-state transition
kernels. Row normalization and the maximizing matrix are derived from observed
counts. No supplied maximum-likelihood or desired-optimizer contract is used. -/
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [DecidableEq E] [Countable E]

theorem transitionMLE_row_real_likelihood (η : ℕ → E) (n : ℕ) (x : E)
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) :
    (∏ k ∈ transitionMLERowIndices η n x, (Q x (η (k+1))).toReal) ≤
      ∏ k ∈ transitionMLERowIndices η n x,
        (transitionMLECompletedKernel η n x (η (k+1))).toReal := by
  let s := transitionMLERowIndices η n x
  have hfinite (y : E) : Q x y ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top (by rw [hQ]; simp) y
  have hsum : ∑ y ∈ s.image (fun k => η (k+1)), (Q x y).toReal ≤ 1 := by
    have hle : (∑ y ∈ s.image (fun k => η (k+1)), Q x y) ≤ 1 :=
      (ENNReal.sum_le_tsum _).trans_eq (hQ x)
    have hh := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hle
    simpa only [ENNReal.toReal_sum (fun y _ => hfinite y), ENNReal.toReal_one] using hh
  have hcat := transitionMLE_categorical_likelihood s (fun k => η (k+1))
    (fun y => (Q x y).toReal) (fun _ => ENNReal.toReal_nonneg) hsum
  apply hcat.trans_eq
  apply Finset.prod_congr rfl
  intro k hk
  have hn : transitionMLERowCount η n x ≠ 0 :=
    Nat.ne_of_gt (Finset.card_pos.mpr ⟨k,hk⟩)
  rw [transitionMLECompletedKernel, if_neg hn]
  simp only [ENNReal.toReal_div,
    ENNReal.toReal_natCast, transitionMLEPairCount, transitionMLERowCount, s]

theorem transitionMLE_path_real_likelihood (η : ℕ → E) (n : ℕ)
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) :
    (∏ k ∈ Finset.range n, (Q (η k) (η (k+1))).toReal) ≤
      ∏ k ∈ Finset.range n, (transitionMLECompletedKernel η n (η k) (η (k+1))).toReal := by
  let rows := (Finset.range n).image η
  have hmap : ∀ k ∈ Finset.range n, η k ∈ rows :=
    fun k hk => Finset.mem_image_of_mem η hk
  rw [← Finset.prod_fiberwise_of_maps_to hmap (fun k => (Q (η k) (η (k+1))).toReal),
    ← Finset.prod_fiberwise_of_maps_to hmap
      (fun k => (transitionMLECompletedKernel η n (η k) (η (k+1))).toReal)]
  apply Finset.prod_le_prod₀
  · intro x hx
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  · intro x hx
    calc
      _ = ∏ k ∈ transitionMLERowIndices η n x, (Q x (η (k+1))).toReal := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [(Finset.mem_filter.mp hk).2]
      _ ≤ _ := transitionMLE_row_real_likelihood η n x Q hQ
      _ = _ := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [(Finset.mem_filter.mp hk).2]

theorem transitionMLE_kernel_path_product_le_one (Q : E → E → ℝ≥0∞)
    (hQ : ∀ x, ∑' y, Q x y = 1) (η : ℕ → E) (n : ℕ) :
    (∏ k ∈ Finset.range n, Q (η k) (η (k+1))) ≤ 1 := by
  have hentry (x y : E) : Q x y ≤ 1 :=
    (ENNReal.le_tsum y).trans_eq (hQ x)
  calc
    _ ≤ ∏ _k ∈ Finset.range n, (1 : ℝ≥0∞) :=
      Finset.prod_le_prod (fun k _ => hentry _ _)
    _ = _ := by simp

theorem transitionMLE_path_likelihood_maximal (η : ℕ → E) (n : ℕ)
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) :
    (∏ k ∈ Finset.range n, Q (η k) (η (k+1))) ≤
      ∏ k ∈ Finset.range n, transitionMLECompletedKernel η n (η k) (η (k+1)) := by
  have hq := (transitionMLE_kernel_path_product_le_one Q hQ η n).trans_lt (by simp : (1 : ℝ≥0∞) < ⊤)
  have hp := (transitionMLE_kernel_path_product_le_one (transitionMLECompletedKernel η n)
    (transitionMLECompletedKernel_row_sum η n) η n).trans_lt (by simp : (1 : ℝ≥0∞) < ⊤)
  apply (ENNReal.toReal_le_toReal hq.ne hp.ne).mp
  simpa only [ENNReal.toReal_prod] using transitionMLE_path_real_likelihood η n Q hQ

def transitionMLEPathLikelihood (ν : E → ℝ≥0∞) (Q : E → E → ℝ≥0∞)
    (η : ℕ → E) (n : ℕ) : ℝ≥0∞ :=
  ν (η 0) * ∏ k ∈ Finset.range n, Q (η k) (η (k+1))

theorem transitionMLE_full_likelihood_maximal (ν : E → ℝ≥0∞) (η : ℕ → E) (n : ℕ)
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) :
    transitionMLEPathLikelihood ν Q η n ≤
      transitionMLEPathLikelihood ν (transitionMLECompletedKernel η n) η n := by
  unfold transitionMLEPathLikelihood
  exact mul_le_mul_right (transitionMLE_path_likelihood_maximal η n Q hQ) _

theorem transitionMLE_log_likelihood_maximal (ν : E → ℝ≥0∞) (η : ℕ → E) (n : ℕ)
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) :
    ENNReal.log (transitionMLEPathLikelihood ν Q η n) ≤
      ENNReal.log (transitionMLEPathLikelihood ν (transitionMLECompletedKernel η n) η n) :=
  ENNReal.log_monotone (transitionMLE_full_likelihood_maximal ν η n Q hQ)

end ProSto.Markov
