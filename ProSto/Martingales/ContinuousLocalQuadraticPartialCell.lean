import ProSto.Martingales.ContinuousLocalSimpleQuadraticVariation

/-! The only possible decrease of a clamped quadratic sum is the single
cell containing the earlier time. This deterministic estimate underlies
monotonicity of the genuinely constructed limiting clock. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_quadratic_partial_cell_bound {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0) (ha : Monotone a)
    (N j : ℕ) (hj : j < N) (s t : ℝ≥0) (hst : s ≤ t)
    (hjs : a j ≤ s) (hsj : s ≤ a (j+1)) (ω : Ω) :
    continuousLocal_simpleQuadraticSum M a N s ω ≤
      continuousLocal_simpleQuadraticSum M a N t ω+(M s ω-M (a j) ω)^2 := by
  classical
  have hterm (i : ℕ) (hi : i ∈ Finset.range N) :
      (M (min s (a (i+1))) ω-M (min s (a i)) ω)^2 ≤
      (M (min t (a (i+1))) ω-M (min t (a i)) ω)^2+
        if i=j then (M s ω-M (a j) ω)^2 else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle : a (i+1) ≤ s := (ha (by omega)).trans hjs
      have hi0 : a i ≤ s := (ha (Nat.le_succ i)).trans hle
      simp only [min_eq_right hle,min_eq_right hi0,
        min_eq_right (hle.trans hst),min_eq_right (hi0.trans hst),ite_eq_right (ne_of_lt hij),add_zero,le_refl]
    · simp only [min_eq_left hsj,min_eq_right hjs]
      split_ifs <;> linarith [sq_nonneg (M (min t (a (i+1))) ω-M (min t (a i)) ω)]
    · have hi0 : s ≤ a i := hsj.trans (ha (by omega))
      simp only [min_eq_left hi0,min_eq_left (hi0.trans (ha (Nat.le_succ i))),sub_self,
        zero_pow (by decide : 2 ≠ 0),ite_eq_right (ne_of_gt hji),add_zero]
      exact sq_nonneg _
  have hh := Finset.sum_le_sum hterm
  simpa only [continuousLocal_simpleQuadraticSum,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_range.mpr hj,ite_eq_left] using hh

end
end ProSto.Martingales
