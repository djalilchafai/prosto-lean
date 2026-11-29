import ProSto.Martingales.TransformAdapted

/-! The finite stochastic integral preceding the source lemma `marpon`. -/

open MeasureTheory
namespace ProSto.Martingales

variable {Ω : Type*} (H X : ℕ → Ω → ℝ)

theorem source_discrete_transform_formula :
    (∀ ω, discreteTransform H X 0 ω = 0) ∧
    (∀ n ω, discreteTransform H X n ω =
      ∑ k ∈ Finset.Icc 1 n, H k ω * (X k ω - X (k-1) ω)) ∧
    (∀ n ω, discreteTransform H X (n+1) ω - discreteTransform H X n ω =
      H (n+1) ω * (X (n+1) ω - X n ω)) := by
  refine ⟨fun ω => by simp [discreteTransform], fun _ _ => rfl, ?_⟩
  intro n ω
  simp [discreteTransform, Finset.sum_Icc_succ_top]

theorem source_discrete_transform_zero_index (G : ℕ → Ω → ℝ)
    (he : ∀ k, 1 ≤ k → H k = G k) : discreteTransform H X = discreteTransform G X := by
  funext n ω
  exact Finset.sum_congr rfl fun k hk => by rw [he k (Finset.mem_Icc.mp hk).1]

theorem source_discrete_transform_unit (n : ℕ) (ω : Ω) :
    discreteTransform (fun _ _ => 1) X n ω = X n ω - X 0 ω := by
  induction n with
  | zero => simp [discreteTransform]
  | succ n ih =>
    have hs := (source_discrete_transform_formula (fun _ _ => 1) X).2.2 n ω
    rw [ih, one_mul] at hs
    linarith

/-- A walk given by its successive steps has those same steps weighted by H. -/
theorem source_discrete_transform_weighted_steps (ξ : ℕ → Ω → ℝ)
    (hx : ∀ k ω, X (k+1) ω = X k ω + ξ k ω) (n : ℕ) (ω : Ω) :
    discreteTransform H X n ω = ∑ k ∈ Finset.range n, H (k+1) ω * ξ k ω := by
  induction n with
  | zero => simp [discreteTransform]
  | succ n ih =>
    have hs := (source_discrete_transform_formula H X).2.2 n ω
    rw [hx n ω, add_sub_cancel_left] at hs
    rw [Finset.sum_range_succ, ← ih]
    linarith

end ProSto.Martingales
