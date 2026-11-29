import ProSto.Brownian.SourceKolmogorovDyadicConstants

/-! English D23. Cofinality is the precise order condition needed for
the monotonicity step with the countable intersection of good events. -/
open MeasureTheory Set
open scoped NNReal ENNReal
namespace ProSto.Brownian

theorem english_kolmogorov_cofinal_exponents_iff (a : ℝ) (u : ℕ → ℝ) :
    (∀ γ ∈ Ioo 0 a, ∃ j, γ ≤ u j) ↔
    (∀ V : ℝ → Prop, (∀ x y, x ≤ y → V y → V x) →
      (∀ n, V (u n)) → ∀ γ ∈ Ioo 0 a, V γ) := by
  constructor
  · intro h V hl hu γ hγ
    obtain ⟨j,hj⟩ := h γ hγ
    exact hl γ _ hj (hu j)
  · intro h
    exact h (fun x => ∃ j, x ≤ u j) (fun _ _ hxy ⟨j,hj⟩ => ⟨j,hxy.trans hj⟩)
      (fun n => ⟨n,le_rfl⟩)

theorem english_kolmogorov_arbitrary_sequence_does_not_cover :
    ∃ (P : Measure (Fin 2)) (A : ℝ → Set (Fin 2)) (u : ℕ → ℝ),
      IsProbabilityMeasure P ∧ (∀ γ, MeasurableSet (A γ) ∧ P (A γ) = 1) ∧
      (∀ x y, x ≤ y → A y ⊆ A x) ∧ (∀ n, u n ∈ Ioo 0 1) ∧
      (P (⋂ n, A (u n)) = 1) ∧
      ∃ ω ∈ ⋂ n, A (u n), ∃ γ ∈ Ioo 0 1, ω ∉ A γ := by
  classical
  let A := fun (γ : ℝ) => if γ ≤ 1/4 then (univ : Set (Fin 2)) else {0}
  let u := fun (_ : ℕ) => (1/4 : ℝ)
  have hI : (⋂ n, A (u n)) = univ := by simp [A,u]
  refine ⟨Measure.dirac 0,A,u,inferInstance,?_,?_,fun _ => by norm_num [u],by rw [hI,measure_univ],?_⟩
  · intro γ; simp [A]
  · intro x y hxy
    by_cases hx : x ≤ 1/4
    · simp only [A,ite_eq_left hx,subset_univ]
    · simp only [A,ite_eq_right hx,ite_eq_right (fun hy : y ≤ 1/4 => hx (hxy.trans hy)),Subset.rfl]
  · refine ⟨1,by rw [hI]; trivial,1/2,by norm_num,by norm_num [A]⟩

end ProSto.Brownian
