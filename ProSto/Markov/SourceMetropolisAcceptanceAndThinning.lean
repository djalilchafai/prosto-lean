import ProSto.Markov.MetropolisFullSourceTheorem

/-! Exact source acceptance, scaling invariance, truncation, and both oriented flows. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

omit [Countable E] [DecidableEq E] in
theorem metropolis_acceptance_scaling (μ : E → ℝ) (R : E → E → ℝ) (x y : E)
    (c : ℝ) (hc : 0 < c) :
    let a := fun (m : E → ℝ) => mhAcceptance (m x) (m y) (R x y) (R y x)
    a μ = (if 0 < R x y then min 1 (μ y * R y x / (μ x * R x y)) else 0) ∧
      a (fun u => c * μ u) = a μ := by
  intro a
  refine ⟨rfl,?_⟩
  unfold a mhAcceptance
  split_ifs
  · congr 1
    rw [mul_assoc,mul_assoc, mul_div_mul_left _ _ hc.ne']
  · rfl

omit [Countable E] [DecidableEq E] in
theorem metropolis_acceptance_defect (μ : E → ℝ) (R : E → E → ℝ) (x y : E)
    (mx : 0 < μ x) (my : 0 < μ y) (p : 0 < R x y) (q : 0 < R y x) :
    (mhAcceptance (μ x) (μ y) (R x y) (R y x) = 1 ↔ μ x * R x y ≤ μ y * R y x) ∧
    ((mhAcceptance (μ x) (μ y) (R x y) (R y x) = 1 ∧
      mhAcceptance (μ y) (μ x) (R y x) (R x y) = 1) ↔ μ x * R x y = μ y * R y x) := by
  simp [mhAcceptance,p,q,one_le_div (mul_pos mx p),one_le_div (mul_pos my q),le_antisymm_iff]

theorem metropolis_entry_and_thinning (μ : E → ℝ) (R : E → E → ℝ)
    (m : ∀ x, 0 < μ x) (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1) :
    (∀ x y, x ≠ y →
      mhHastingsEntry μ R x y = R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x) ∧
      0 ≤ mhHastingsEntry μ R x y ∧ mhHastingsEntry μ R x y ≤ R x y) ∧
    (∀ x, mhHastingsEntry μ R x x = 1 - ∑' y, if y = x then 0 else mhHastingsEntry μ R x y) ∧
    (∀ x, HasSum (mhHastingsEntry μ R x) 1) ∧ ∀ x, R x x ≤ mhHastingsEntry μ R x x := by
  refine ⟨?_,?_,?_,metropolis_diagonal_ge_proposal μ R m nr rows⟩
  · intro x y ne
    have h := metropolisOffDiagonal_bounds (μ x) (μ y) (R x y) (R y x) (m x) (m y).le (nr _ _) (nr _ _)
    simpa [mhHastingsEntry,ne,metropolisOffDiagonal,mhAcceptance,metropolisAcceptance] using h
  · intro x
    simp only [mhHastingsEntry,ite_true,sub_right_inj]
    apply tsum_congr
    intro y
    by_cases h : x = y <;> simp [mhOffDiagonalEntry,h,eq_comm]
  · intro x
    obtain ⟨_,summable,eq⟩ := mhHastingsEntry_stochastic_row μ R m nr rows x
    exact eq ▸ summable.hasSum

omit [Countable E] in
theorem metropolis_both_oriented_flows (μ : E → ℝ) (R : E → E → ℝ)
    (m : ∀ x, 0 < μ x) (nr : ∀ x y, 0 ≤ R x y)
    (supp : ∀ x y, R x y = 0 ↔ R y x = 0) (x y : E) (ne : x ≠ y) (pos : 0 < R x y) :
    let f := μ x * mhHastingsEntry μ R x y
    f = R x y * min (μ x) (μ y * R y x / R x y) ∧
    f = min (μ x * R x y) (μ y * R y x) ∧
    f = R y x * min (μ y) (μ x * R x y / R y x) ∧
    f = μ y * mhHastingsEntry μ R y x := by
  intro f
  have q : 0 < R y x := lt_of_le_of_ne (nr _ _) fun hz => pos.ne' ((supp x y).mpr hz.symm)
  have eq (u v : E) (huv : u ≠ v) (p : 0 < R u v) (r : 0 < R v u) :
      μ u * mhHastingsEntry μ R u v = min (μ u * R u v) (μ v * R v u) := by
    simpa [mhHastingsEntry,huv,mhAcceptance,p] using
      metropolis_off_diagonal_flow (μ u) (μ v) (R u v) (R v u) (m u) (m v) p r
  have mid : f = min (μ x * R x y) (μ y * R y x) := eq x y ne pos q
  have expand (u v : E) (p : 0 < R u v) :
      R u v * min (μ u) (μ v * R v u / R u v) = min (μ u * R u v) (μ v * R v u) := by
    rw [mul_min_of_nonneg _ _ p.le, mul_comm (R u v) (μ u)]
    congr 1
    field_simp
  exact ⟨mid.trans (expand x y pos).symm, mid,mid.trans ((min_comm _ _).trans (expand y x q).symm),
    mid.trans ((min_comm _ _).trans (eq y x (Ne.symm ne) q pos).symm)⟩

end ProSto.Markov
