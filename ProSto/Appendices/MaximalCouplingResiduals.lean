import Mathlib

/-!
# Disjoint residual laws in the maximal-coupling construction

Source: `ch-appendices.tex`, proof of Lemma `vt`, item (v), cases `p=0` and
`p=1` (lines 85–96), plus the residual-support observation used in the middle
case (lines 100–105). This file formalizes the disjoint residual-support
fact, both endpoint implications for finite PMFs, and the independent and
copied-variable endpoint couplings. The full middle-case mixture is in
`MaximalCouplingMiddle.lean`.
-/

namespace ProSto.Appendices

noncomputable section

/-- At each state, at least one of the two masses left after removing their
pointwise overlap is zero. This is the support-disjointness assertion used in
the middle case of the course's maximal-coupling construction (`vt`, item (v),
lines 100–105). -/
theorem one_residual_zero_at_each_state {α : Type*}
    (μ ν : α → ℝ) (x : α) :
    μ x - min (μ x) (ν x) = 0 ∨ ν x - min (μ x) (ν x) = 0 := by
  by_cases h : μ x ≤ ν x
  · left
    simp [min_eq_left h]
  · right
    have h' : ν x ≤ μ x := le_of_not_ge h
    simp [min_eq_right h']

/-! ### The endpoint `p = 1`

When the two laws agree, the course takes `Y = X`. The following is that
construction as a PMF on the product space. -/

/-- The diagonal law obtained by sampling once and copying the value. -/
def copiedCoupling {α : Type*} (μ : PMF α) : PMF (α × α) :=
  μ.map (fun x => (x, x))

/-- Both marginals of the copied coupling are the original law. -/
theorem copiedCoupling_marginals {α : Type*} (μ : PMF α) :
    (copiedCoupling μ).map Prod.fst = μ ∧
      (copiedCoupling μ).map Prod.snd = μ := by
  constructor <;> simp [copiedCoupling, PMF.map_comp, Function.comp_def]
  · convert PMF.map_id μ using 1; rfl
  · convert PMF.map_id μ using 1; rfl

/-- The copied variables agree with probability one. -/
theorem copiedCoupling_diagonal_mass {α : Type*} [Fintype α]
    (μ : PMF α) : ∑ x : α, copiedCoupling μ (x, x) = 1 := by
  classical
  simp [copiedCoupling, PMF.map_apply]
  calc
    ∑ x : α, μ x = ∑' x : α, μ x := by rw [tsum_fintype]
    _ = 1 := μ.tsum_coe

/-! ### The endpoint `p = 0`

The course uses independent variables in this case. `PMF.bind` expresses the
first draw followed by an independent draw from the fixed law ν. -/

/-- The independent joint law, built by first sampling μ and then ν. -/
def independentCoupling {α : Type*} (μ ν : PMF α) : PMF (α × α) :=
  μ.bind fun x => ν.map (fun y => (x, y))

/-- The two coordinate laws of the independent joint law are μ and ν. -/
theorem independentCoupling_marginals {α : Type*} (μ ν : PMF α) :
    (independentCoupling μ ν).map Prod.fst = μ ∧
      (independentCoupling μ ν).map Prod.snd = ν := by
  constructor
  · rw [independentCoupling, PMF.map_bind]
    have h : ∀ x : α, (ν.map (fun y => (x, y))).map Prod.fst = PMF.pure x := by
      intro x
      rw [PMF.map_comp]
      convert PMF.map_const ν x using 1; rfl
    simp [h]
  · rw [independentCoupling, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    have h : PMF.map (fun x : α => x) ν = ν := by
      convert PMF.map_id ν using 1; rfl
    rw [h]
    exact PMF.bind_const μ ν

/-- The mass of a diagonal point under the independent joint law is the product
of its marginal masses. -/
theorem independentCoupling_diagonal_point {α : Type*} [Fintype α]
    (μ ν : PMF α) (x : α) :
    independentCoupling μ ν (x, x) = μ x * ν x := by
  classical
  simp only [independentCoupling, PMF.bind_apply, PMF.map_apply,
    tsum_fintype, Prod.mk.injEq]
  have hinner (a : α) :
      (∑ b : α, if x = a ∧ x = b then ν b else 0) =
        if x = a then ν x else 0 := by
    by_cases h : x = a
    · subst a
      simp
    · simp [h]
  calc
    (∑ a : α, μ a * ∑ b : α, if x = a ∧ x = b then ν b else 0) =
        ∑ a : α, μ a * (if x = a then ν x else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hinner a]
    _ = μ x * ν x := by simp

/-- With disjoint marginal supports, the independent coupling has zero
diagonal mass, as in the course's `p = 0` case. -/
theorem independentCoupling_diagonal_mass_eq_zero {α : Type*} [Fintype α]
    (μ ν : PMF α) (hdisjoint : ∀ x, μ x = 0 ∨ ν x = 0) :
    ∑ x : α, independentCoupling μ ν (x, x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  rw [independentCoupling_diagonal_point]
  rcases hdisjoint x with h | h
  · simp [h]
  · simp [h]

/-! ### Relating the endpoint overlap masses to the source cases -/

/-- Zero total overlap forces the two PMF supports to be disjoint, as asserted
in the source using item (iv), proof of `vt` (v), lines 85–89. -/
theorem zero_overlap_implies_supports_disjoint {α : Type*} [Fintype α]
    (μ ν : PMF α) (hoverlap : (∑ x, min (μ x) (ν x)) = 0) :
    Disjoint μ.support ν.support := by
  classical
  rw [Set.disjoint_left]
  intro x hxμ hxν
  have hterm : min (μ x) (ν x) ≤ ∑ y, min (μ y) (ν y) :=
    Finset.univ.single_le_sum (fun y _ => (bot_le : (0 : ENNReal) ≤ min (μ y) (ν y)))
      (Finset.mem_univ x)
  rw [hoverlap] at hterm
  have hmin : min (μ x) (ν x) = 0 := le_antisymm hterm bot_le
  have hzero := (min_eq_zero).1 hmin
  rcases hzero with hzero | hzero
  · exact (μ.mem_support_iff x).1 hxμ hzero
  · exact (ν.mem_support_iff x).1 hxν hzero

/-- If the total overlap is one, then the two PMFs coincide, as asserted in
the source's `p=1` case, lines 90–93. -/
theorem full_overlap_implies_equal {α : Type*} [Fintype α]
    (μ ν : PMF α) (hoverlap : (∑ x, min (μ x) (ν x)) = 1) : μ = ν := by
  classical
  have hμtotal : ∑ x, μ x = 1 := by
    calc ∑ x, μ x = ∑' x, μ x := (tsum_fintype _).symm
    _ = 1 := μ.tsum_coe
  have hνtotal : ∑ x, ν x = 1 := by
    calc ∑ x, ν x = ∑' x, ν x := (tsum_fintype _).symm
    _ = 1 := ν.tsum_coe
  have hfirst_sum : (∑ x, (μ x - min (μ x) (ν x))) = 0 := by
    have hsum : (∑ x, min (μ x) (ν x)) +
        (∑ x, (μ x - min (μ x) (ν x))) = 1 := by
      calc
        (∑ x, min (μ x) (ν x)) + (∑ x, (μ x - min (μ x) (ν x))) =
            ∑ x, (min (μ x) (ν x) + (μ x - min (μ x) (ν x))) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ x, μ x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact add_tsub_cancel_of_le (min_le_left (μ x) (ν x))
        _ = 1 := hμtotal
    rw [hoverlap] at hsum
    have hres : (∑ x, (μ x - min (μ x) (ν x))) = 1 - 1 :=
      ENNReal.eq_sub_of_add_eq (ne_of_lt ENNReal.one_lt_top)
        (by simpa [add_comm] using hsum)
    simpa using hres
  have hsecond_sum : (∑ x, (ν x - min (μ x) (ν x))) = 0 := by
    have hsum : (∑ x, min (μ x) (ν x)) +
        (∑ x, (ν x - min (μ x) (ν x))) = 1 := by
      calc
        (∑ x, min (μ x) (ν x)) + (∑ x, (ν x - min (μ x) (ν x))) =
            ∑ x, (min (μ x) (ν x) + (ν x - min (μ x) (ν x))) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ x, ν x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact add_tsub_cancel_of_le (min_le_right (μ x) (ν x))
        _ = 1 := hνtotal
    rw [hoverlap] at hsum
    have hres : (∑ x, (ν x - min (μ x) (ν x))) = 1 - 1 :=
      ENNReal.eq_sub_of_add_eq (ne_of_lt ENNReal.one_lt_top)
        (by simpa [add_comm] using hsum)
    simpa using hres
  have hfirst : ∀ x, μ x - min (μ x) (ν x) = 0 := by
    intro x
    have hle : μ x - min (μ x) (ν x) ≤ ∑ y, (μ y - min (μ y) (ν y)) :=
      Finset.univ.single_le_sum
        (fun y _ => (bot_le : (0 : ENNReal) ≤ μ y - min (μ y) (ν y)))
        (Finset.mem_univ x)
    rw [hfirst_sum] at hle
    exact le_antisymm hle bot_le
  have hsecond : ∀ x, ν x - min (μ x) (ν x) = 0 := by
    intro x
    have hle : ν x - min (μ x) (ν x) ≤ ∑ y, (ν y - min (μ y) (ν y)) :=
      Finset.univ.single_le_sum
        (fun y _ => (bot_le : (0 : ENNReal) ≤ ν y - min (μ y) (ν y)))
        (Finset.mem_univ x)
    rw [hsecond_sum] at hle
    exact le_antisymm hle bot_le
  ext x
  have hμν : μ x ≤ ν x :=
    ((tsub_eq_zero_iff_le).1 (hfirst x)).trans (min_le_right (μ x) (ν x))
  have hνμ : ν x ≤ μ x :=
    ((tsub_eq_zero_iff_le).1 (hsecond x)).trans (min_le_left (μ x) (ν x))
  exact le_antisymm hμν hνμ

/-- The endpoint `p=0`: the source's independent coupling has the required
marginals and zero diagonal mass. -/
theorem zero_overlap_coupling {α : Type*} [Fintype α]
    (μ ν : PMF α) (hoverlap : (∑ x, min (μ x) (ν x)) = 0) :
    ∃ joint : PMF (α × α),
      joint.map Prod.fst = μ ∧ joint.map Prod.snd = ν ∧
        (∑ x, joint (x, x)) = 0 := by
  have hdisjoint := zero_overlap_implies_supports_disjoint μ ν hoverlap
  have hpoint : ∀ x, μ x = 0 ∨ ν x = 0 := by
    intro x
    by_cases hμ : μ x = 0
    · exact Or.inl hμ
    · by_cases hν : ν x = 0
      · exact Or.inr hν
      · have hxμ := (μ.mem_support_iff x).2 hμ
        have hxν := (ν.mem_support_iff x).2 hν
        exact False.elim (Set.disjoint_left.mp hdisjoint hxμ hxν)
  refine ⟨independentCoupling μ ν, ?_⟩
  refine ⟨(independentCoupling_marginals μ ν).1, ?_⟩
  exact ⟨(independentCoupling_marginals μ ν).2,
    independentCoupling_diagonal_mass_eq_zero μ ν hpoint⟩

/-- The endpoint `p=1`: the source's copied variable has the required
marginals and diagonal mass one. -/
theorem full_overlap_coupling {α : Type*} [Fintype α]
    (μ ν : PMF α) (hoverlap : (∑ x, min (μ x) (ν x)) = 1) :
    ∃ joint : PMF (α × α),
      joint.map Prod.fst = μ ∧ joint.map Prod.snd = ν ∧
        (∑ x, joint (x, x)) = 1 := by
  have hμν : μ = ν := full_overlap_implies_equal μ ν hoverlap
  refine ⟨copiedCoupling μ, ?_⟩
  refine ⟨(copiedCoupling_marginals μ).1, ?_⟩
  refine ⟨?_, copiedCoupling_diagonal_mass μ⟩
  simpa [hμν] using (copiedCoupling_marginals μ).2

end
end ProSto.Appendices
