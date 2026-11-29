import ProSto.Markov.ConstructCmCountableStateRecurrence

/-!
# Detailed balance and reversal of finite path weights

Source: `ch-markov.tex`, Mesures réversibles (i). The balance factors are
moved along a finite path without division, so zero masses and zero transitions
are allowed. No Markov or path-law conclusion is assumed.
-/

open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*}

/-- The source detailed-balance equation for a transition matrix. -/
def SourceDetailedBalance (μ : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) : Prop :=
  ∀ x y, μ x * K x y = μ y * K y x

/-- Move the initial mass through the path one edge at a time. -/
theorem sourceDetailedBalance_chain_product
    (μ : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (h : SourceDetailedBalance μ K) :
    ∀ n (a : Fin (n + 1) → E),
      μ (a 0) * (∏ i : Fin n, K (a i.castSucc) (a i.succ)) =
        μ (a (Fin.last n)) * (∏ i : Fin n, K (a i.succ) (a i.castSucc)) := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    have ht := ih (fun i => a i.succ)
    simp only [Fin.prod_univ_succ]
    calc
      μ (a 0) * (K (a 0) (a 1) *
          ∏ i : Fin n, K (a i.succ.castSucc) (a i.succ.succ)) =
          (μ (a 0) * K (a 0) (a 1)) *
            ∏ i : Fin n, K (a i.succ.castSucc) (a i.succ.succ) := by ac_rfl
      _ = (μ (a 1) * K (a 1) (a 0)) *
            ∏ i : Fin n, K (a i.succ.castSucc) (a i.succ.succ) := by rw [h]
      _ = (μ (a 1) * ∏ i : Fin n, K (a i.castSucc.succ) (a i.succ.succ)) *
            K (a 1) (a 0) := by ac_rfl
      _ = (μ (a (Fin.last n).succ) *
            ∏ i : Fin n, K (a i.succ.succ) (a i.castSucc.succ)) *
            K (a 1) (a 0) := by
        exact congrArg (fun z => z * K (a 1) (a 0)) (by simpa using ht)
      _ = μ (a (Fin.last (n + 1))) * (K (a 1) (a 0) *
            ∏ i : Fin n, K (a i.succ.succ) (a i.succ.castSucc)) := by ac_rfl

/-- Detailed balance gives the literal reversed finite path weight. -/
theorem sourceDetailedBalance_finitePathWeight_reverse
    [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (h : SourceDetailedBalance μ K) (n : ℕ) (a : Fin (n + 1) → E) :
    constructCmEFinitePathWeight μ K n a =
      constructCmEFinitePathWeight μ K n (fun i => a i.rev) := by
  change μ (a 0) * (∏ i : Fin n, K (a i.castSucc) (a i.succ)) = _
  rw [sourceDetailedBalance_chain_product μ K h]
  unfold constructCmEFinitePathWeight
  change μ (a (Fin.last n)) * _ = μ (a (Fin.last n)) *
    (∏ i : Fin n, K (a i.castSucc.rev) (a i.succ.rev))
  congr 1
  simpa only [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ] using
    (Equiv.prod_comp (Fin.revPerm (n := n))
      (fun i : Fin n => K (a i.succ) (a i.castSucc))).symm

end ProSto.Markov
