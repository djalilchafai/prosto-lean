import ProSto.Brownian.ItoSourceElementaryRefinement

/-! Exact raw finite elementary-integrand refinement. A deterministic
threshold path converts each [s,t) cell into an increment, so all grid knots
and repeated times are included in the same algebraic identity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSourceIcoCell_threshold_increment (s t r u : ℝ) (hst : s ≤ t) :
    (if r ∈ Ico s t then u else 0) =
      u*((if r<t then 1 else 0)-(if r<s then 1 else 0)) := by
  classical
  by_cases hs : r<s
  · have ht : r<t := hs.trans_le hst
    simp [hs,ht,not_le.mpr hs]
  · have hsr : s≤r := le_of_not_gt hs
    by_cases ht : r<t
    · simp [hs,ht,hsr]
    · simp [hs,ht,hsr]

lemma itoSourceElementaryCadlagIntegrand_threshold_sum {Ω : Type*}
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ)
    (N : ℕ) (r : ℝ) (ω : Ω) :
    itoSourceElementaryCadlagIntegrand τ U N r ω =
      itoSourceElementarySum (fun t (_ : Ω) => if r<(t : ℝ) then 1 else 0) τ U N ω := by
  classical
  unfold itoSourceElementaryCadlagIntegrand itoSourceElementarySum
  apply Finset.sum_congr rfl
  intro i hi
  exact itoSourceIcoCell_threshold_increment _ _ _ _ (by exact_mod_cast hτ (Nat.le_succ i))

/-- Raw [s,t) elementary functions agree everywhere under actual uniform
refinement, including outside the horizon and at all boundary knots. -/
theorem itoSourceElementaryCadlagIntegrand_uniform_refinement {Ω : Type*}
    (σ : ℕ → ℝ≥0) (hσ : Monotone σ) (U : ℕ → Ω → ℝ)
    (M : ℕ) (hM : 0<M) (N : ℕ) (r : ℝ) (ω : Ω) :
    itoSourceElementaryCadlagIntegrand (fun i => σ (M*i)) U N r ω =
      itoSourceElementaryCadlagIntegrand σ (fun j => U (j/M)) (M*N) r ω := by
  have hcoarse : Monotone (fun i => σ (M*i)) :=
    fun _ _ h => hσ (Nat.mul_le_mul_left M h)
  rw [itoSourceElementaryCadlagIntegrand_threshold_sum _ hcoarse,
    itoSourceElementaryCadlagIntegrand_threshold_sum _ hσ]
  exact itoSourceElementarySum_uniform_refinement _ σ U M hM N ω

end
end ProSto.Brownian
