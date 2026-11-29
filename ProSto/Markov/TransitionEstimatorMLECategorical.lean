import ProSto.Markov.TransitionEstimatorMLEProductBound

/-! Finite observations maximize their categorical likelihood at their actual
empirical frequencies. The alphabet need not be finite. Only the finitely many
observed values enter the calculation, so this applies to each countable-state
transition row without a finite-state restriction. -/
open scoped BigOperators
noncomputable section
namespace ProSto.Markov

theorem transitionMLE_categorical_likelihood
    {I E : Type*} [DecidableEq E] (s : Finset I) (f : I → E) (p : E → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y ∈ s.image f, p y ≤ 1) :
    (∏ i ∈ s, p (f i)) ≤
      ∏ i ∈ s, (((s.filter (fun j => f j = f i)).card : ℝ) / (s.card : ℝ)) := by
  classical
  by_cases hs : s = ∅
  · subst s
    simp
  let c : E → ℕ := fun y => (s.filter (fun i => f i = y)).card
  let q : I → ℝ := fun i => (c (f i) : ℝ) / (s.card : ℝ)
  have hN : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have hc (y : E) (hy : y ∈ s.image f) : (0 : ℝ) < c y := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact_mod_cast (Finset.card_pos.mpr ⟨i, by simp [hi]⟩ : 0 < (s.filter (fun j => f j = f i)).card)
  have hq (i : I) (hi : i ∈ s) : 0 < q i :=
    div_pos (hc (f i) (Finset.mem_image_of_mem f hi)) hN
  have hratio : ∑ i ∈ s, p (f i) / q i = (s.card : ℝ) * ∑ y ∈ s.image f, p y := by
    calc
      _ = ∑ y ∈ s.image f, ∑ i ∈ s.filter (fun j => f j = y), p (f i) / q i :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi) _).symm
      _ = ∑ y ∈ s.image f, (s.card : ℝ) * p y := by
        apply Finset.sum_congr rfl
        intro y hy
        have he : (∑ i ∈ s.filter (fun j => f j = y), p (f i) / q i) =
            (c y : ℝ) * (p y / ((c y : ℝ) / (s.card : ℝ))) := by
          calc
            _ = ∑ _i ∈ s.filter (fun j => f j = y), p y / ((c y : ℝ) / (s.card : ℝ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [q, (Finset.mem_filter.mp hi).2]
            _ = _ := by simp [c, nsmul_eq_mul]
        rw [he]
        have hcy := (hc y hy).ne'
        field_simp
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hbound : ∏ i ∈ s, p (f i) / q i ≤ 1 := by
    apply transitionMLE_prod_le_one_of_sum_le_card s _
    · intro i hi
      exact div_nonneg (hp (f i)) (hq i hi).le
    · rw [hratio]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum hN.le
  have hqprod : 0 < ∏ i ∈ s, q i := Finset.prod_pos (fun i hi => hq i hi)
  rw [Finset.prod_div_distrib] at hbound
  exact (div_le_one hqprod).mp hbound

end ProSto.Markov
