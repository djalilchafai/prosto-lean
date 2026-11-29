import ProSto.Martingales.ClosedMartingaleSourceEquivalence
import ProSto.Martingales.SourceDiscreteMartingaleCriteria

/-! Linear combinations, closed martingales, and adapted monotone processes. -/
open MeasureTheory ProbabilityTheory Filter
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m)

def sourceMartingaleSubmodule : Submodule ℝ (ℕ → Ω → ℝ) where
  carrier := {M | Martingale M F P}
  zero_mem' := martingale_zero ℝ F P
  add_mem' := Martingale.add
  smul_mem' := fun c _ h => h.smul c

theorem source_martingale_vector_space :
    (∀ M, M ∈ sourceMartingaleSubmodule P F ↔ Martingale M F P) ∧
    ∀ M N : ℕ → Ω → ℝ, Martingale M F P → Martingale N F P →
      ∀ a b : ℝ, Martingale (a • M + b • N) F P ∧
        ∀ n, (∫ ω, (a • M+b • N) 0 ω ∂P) = ∫ ω, (a • M+b • N) n ω ∂P := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  intro M N hM hN a b
  have h := (hM.smul a).add (hN.smul b)
  exact ⟨h,(source_martingale_expectation_orders P F _).1 h⟩

theorem source_closed_conditional_expectation :
    (∀ X : Ω → ℝ, Integrable X P →
      Martingale (fun n => P[X | F n]) F P ∧ UniformIntegrable (fun n => P[X | F n]) 1 P) ∧
    (∀ M : ℕ → Ω → ℝ, Martingale M F P →
      ((∃ X, Integrable X P ∧ ∀ n, M n =ᵐ[P] P[X | F n]) ↔ UniformIntegrable M 1 P)) := by
  constructor
  · intro X hX
    have h := martingale_condExp X F P
    exact ⟨h,(closedMartingale_source_equivalence P F _ h).2.mp ⟨X,hX,fun _ => .rfl⟩⟩
  · intro M hM
    simpa only [eventuallyEq_comm (f := M _)] using (closedMartingale_source_equivalence P F M hM).2

theorem source_adapted_monotone_subsuper (X : ℕ → Ω → ℝ)
    (ha : ∀ n, Measurable[F n] (X n)) (hi : ∀ n, Integrable (X n) P) :
    ((∀ᵐ ω ∂P, Antitone (fun n => X n ω)) → Supermartingale X F P) ∧
    ((∀ᵐ ω ∂P, Monotone (fun n => X n ω)) → Submartingale X F P) := by
  have hself (n) := condExp_of_stronglyMeasurable (F.le n) (ha n).stronglyMeasurable (hi n)
  constructor
  · intro h
    apply supermartingale_nat (fun n => (ha n).stronglyMeasurable) hi
    intro n
    have hnext : X (n+1) ≤ᵐ[P] X n := h.mono fun ω hw => hw (Nat.le_succ n)
    simpa only [hself] using condExp_mono (m := F n) (hi _) (hi _) hnext
  · intro h
    apply submartingale_nat (fun n => (ha n).stronglyMeasurable) hi
    intro n
    have hnext : X n ≤ᵐ[P] X (n+1) := h.mono fun ω hw => hw (Nat.le_succ n)
    simpa only [hself] using condExp_mono (m := F n) (hi _) (hi _) hnext

end ProSto.Martingales
