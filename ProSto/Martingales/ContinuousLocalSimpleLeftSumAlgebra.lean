import ProSto.Martingales.ContinuousLocalSimpleLeftSums

/-! Actual finite-sum quadratic algebra, with clamped physical time and
arbitrary initial values. This identifies the Riemann quadratic sums that
must be controlled for a genuine general bracket construction. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_leftWeight_clamp {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (i : ℕ) (t : ℝ≥0) (ω : Ω) :
    M (a i) ω*(M (min t (a (i+1))) ω-M (min t (a i)) ω)=
      M (min t (a i)) ω*(M (min t (a (i+1))) ω-M (min t (a i)) ω) := by
  by_cases ht : t ≤ a i
  · simp [min_eq_left ht,min_eq_left (ht.trans (ha (Nat.le_succ i)))]
  · rw [min_eq_right (le_of_not_ge ht)]

lemma continuousLocal_simpleLeftSum_quadratic_identity {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0) (ha : Monotone a)
    (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    (M (min t (a N)) ω)^2-(M (min t (a 0)) ω)^2=
      2*continuousLocal_simpleLeftSum M a N t ω+
      ∑ i ∈ Finset.range N, (M (min t (a (i+1))) ω-M (min t (a i)) ω)^2 := by
  induction N with
  | zero => simp [continuousLocal_simpleLeftSum]
  | succ N ih =>
    simp only [continuousLocal_simpleLeftSum,Finset.sum_range_succ] at ih ⊢
    rw [continuousLocal_leftWeight_clamp M a ha N t ω]
    nlinarith [ih]

lemma continuousLocal_simpleLeftSum_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (N : ℕ) : continuousLocal_simpleLeftSum M a N 0=(fun _ => (0 : ℝ)) := by
  funext ω
  simp [continuousLocal_simpleLeftSum]

end
end ProSto.Martingales
