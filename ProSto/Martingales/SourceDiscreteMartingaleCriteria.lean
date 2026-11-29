import Mathlib.Probability.Martingale.Basic

/-! One-step characterizations on the original filtered probability space and
their implications for later times and expectations, French lines 70–99. -/

open MeasureTheory ProbabilityTheory Filter

namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ)

/-- The three source definitions for an adapted integrable real process. -/
theorem source_martingale_successor_criteria (hX : ∀ n, Measurable[F n] (X n))
    (hI : ∀ n, Integrable (X n) P) :
    (Martingale X F P ↔ ∀ n, P[X (n+1) | F n] =ᵐ[P] X n) ∧
    (Submartingale X F P ↔ ∀ n, X n ≤ᵐ[P] P[X (n+1) | F n]) ∧
    (Supermartingale X F P ↔ ∀ n, P[X (n+1) | F n] ≤ᵐ[P] X n) := by
  have ha : StronglyAdapted F X := fun n => (hX n).stronglyMeasurable
  exact ⟨⟨fun h n => h.condExp_ae_eq (Nat.le_succ n),
      fun h => martingale_nat ha hI fun n => (h n).symm⟩,
    ⟨fun h n => h.ae_le_condExp (Nat.le_succ n), submartingale_nat ha hI⟩,
    ⟨fun h n => h.condExp_ae_le (Nat.le_succ n), supermartingale_nat ha hI⟩⟩

/-- The same tests at every strictly later time, and the two-sided order criterion. -/
theorem source_martingale_later_criteria (hX : ∀ n, Measurable[F n] (X n))
    (hI : ∀ n, Integrable (X n) P) :
    (Martingale X F P ↔ Submartingale X F P ∧ Supermartingale X F P) ∧
    (Martingale X F P ↔ ∀ n j, n+1 ≤ j → P[X j | F n] =ᵐ[P] X n) ∧
    (Submartingale X F P ↔ ∀ n j, n+1 ≤ j → X n ≤ᵐ[P] P[X j | F n]) ∧
    (Supermartingale X F P ↔ ∀ n j, n+1 ≤ j → P[X j | F n] ≤ᵐ[P] X n) := by
  obtain ⟨hM,hSub,hSuper⟩ := source_martingale_successor_criteria P F X hX hI
  exact ⟨martingale_iff.trans and_comm,
    ⟨fun h n _ hnj => h.condExp_ae_eq ((Nat.le_succ n).trans hnj),
      fun h => hM.mpr fun n => h n _ le_rfl⟩,
    ⟨fun h n _ hnj => h.ae_le_condExp ((Nat.le_succ n).trans hnj),
      fun h => hSub.mpr fun n => h n _ le_rfl⟩,
    ⟨fun h n _ hnj => h.condExp_ae_le ((Nat.le_succ n).trans hnj),
      fun h => hSuper.mpr fun n => h n _ le_rfl⟩⟩

/-- A martingale preserves its initial expectation. The two ordered versions
give monotone and antitone sequences of expectations. -/
theorem source_martingale_expectation_orders :
    (Martingale X F P → ∀ n, (∫ ω, X 0 ω ∂P) = ∫ ω, X n ω ∂P) ∧
    (Submartingale X F P → Monotone (fun n => ∫ ω, X n ω ∂P)) ∧
    (Supermartingale X F P → Antitone (fun n => ∫ ω, X n ω ∂P)) := by
  constructor
  · intro h n
    simpa using h.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  constructor
  · intro h i j hij
    simpa using h.setIntegral_le hij MeasurableSet.univ
  · intro h i j hij
    simpa using h.setIntegral_le hij MeasurableSet.univ

end ProSto.Martingales
