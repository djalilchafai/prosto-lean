import Mathlib.Probability.Martingale.Basic

/-! Active and commented clauses in the comparison of martingales and Markov
recursions in the French chapter, lines 1560–1563. -/
open MeasureTheory ProbabilityTheory
namespace ProSto.Markov

variable {Ω E : Type*} [m : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The update may use the whole observed history and a new random input.
Its integrable adapted output is a martingale exactly when the resulting
increments have zero conditional expectation given that full past. -/
theorem arbitrary_history_update_martingale {A : Type*} (U : ℕ → Ω → A)
    (update : (n : ℕ) → (Fin (n+1) → E) → A → E)
    (X : ℕ → Ω → E) (F : Filtration ℕ m) (hA : StronglyAdapted F X)
    (hI : ∀ n, Integrable (X n) P)
    (hstep : ∀ n ω, X (n+1) ω =
      X n ω + update n (fun j => X j.val ω) (U n ω)) :
    Martingale X F P ↔ ∀ n,
      P[(fun ω => update n (fun j => X j.val ω) (U n ω)) | F n] =ᵐ[P] 0 := by
  have hd (n : ℕ) : (fun ω => update n (fun j => X j.val ω) (U n ω)) =
      X (n+1) - X n := by
    funext ω
    simp [Pi.sub_apply,hstep,add_sub_cancel_left]
  simp_rw [hd]
  constructor
  · intro h n
    have hs := condExp_sub (hI (n+1)) (hI n) (F n)
    rw [condExp_of_stronglyMeasurable (F.le n) (hA n) (hI n)] at hs
    filter_upwards [hs,h.condExp_ae_eq (Nat.le_succ n)] with ω hsω hω
    simpa only [Pi.sub_apply,hω,sub_self,Pi.zero_apply] using hsω
  · exact martingale_of_condExp_sub_eq_zero_nat hA hI

/-- Conditional expectation onto the observed past is linear modulo almost
sure equality and fixes its image, literally giving a linear projection. -/
theorem conditional_past_linear_projection (F : Filtration ℕ m) (n : ℕ)
    (f g : Ω → E) (hf : Integrable f P) (hg : Integrable g P) (c : ℝ) :
    P[f + g | F n] =ᵐ[P] P[f | F n] + P[g | F n] ∧
      P[c • f | F n] =ᵐ[P] c • P[f | F n] ∧
      P[P[f | F n] | F n] =ᵐ[P] P[f | F n] :=
  ⟨condExp_add hf hg _,condExp_smul c f _,condExp_condExp_of_le le_rfl (F.le n)⟩

end ProSto.Markov
