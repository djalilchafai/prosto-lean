import ProSto.Markov.DirichletSourcePathControl

/-! The archived “killed kernel” terminology at French line 1509. -/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The restriction to the interior is substochastic. Whenever the source
outer boundary is nonempty at least one interior row loses strictly positive
mass and the restricted matrix is not a stochastic transition matrix. -/
theorem dirichlet_killed_substochastic {E : Type*} [Countable E]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (D : Set E)
    (hB : (sourceOuterBoundary K D).Nonempty) :
    (∀ x : D, (∑' y : D, K x y) ≤ 1) ∧
      ∃ x : D, (∑' y : D, K x y) < 1 := by
  classical
  have split (x : D) : (∑' y : D, K x y) + (∑' y : ↥Dᶜ, K x y) = 1 := by
    rw [tsum_subtype,tsum_subtype,←ENNReal.tsum_add,←hK x]
    apply tsum_congr
    intro y
    by_cases hy : y ∈ D <;> simp [Set.indicator,hy]
  have hle (x : D) := (le_add_right (le_refl (∑' y : D, K x y)) :
      (∑' y : D, K x y) ≤ (∑' y : D, K x y)+(∑' y : ↥Dᶜ, K x y))
  refine ⟨fun x => (hle x).trans_eq (split x),?_⟩
  obtain ⟨y,hy,x,hx,hxy⟩ := hB
  let z : D := ⟨x,hx⟩
  have hp : 0 < ∑' w : ↥Dᶜ, K z w :=
    hxy.trans_le (ENNReal.le_tsum (f:=fun w : ↥Dᶜ => K z w) ⟨y,hy⟩)
  refine ⟨z,lt_of_le_of_ne ((hle z).trans_eq (split z)) ?_⟩
  intro he
  have hh := split z
  rw [he] at hh
  exact hp.ne' (ENNReal.add_left_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤) |>.mp
    (by simpa only [add_comm (1 : ℝ≥0∞)] using hh.trans (add_zero (1 : ℝ≥0∞)).symm))

end ProSto.Markov
