import ProSto.Martingales.SnellSourceTheorem

/-! Finite-horizon payoffs depend only on the observed part of the process.
For a martingale all admissible stopping times attain the same value. -/
open MeasureTheory Set
noncomputable section

namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_finite_horizon_payoff_congruence (P : Measure Ω) (F : Filtration ℕ m)
    (X Z : ℕ → Ω → ℝ) (N : ℕ) (he : ∀ n, n ≤ N → X n = Z n) :
    (∀ T : Ω → ℕ, (∀ ω, T ω ≤ N) → (fun ω => X (T ω) ω) = fun ω => Z (T ω) ω) ∧
    snellSourceExpectedPayoffs P F X N = snellSourceExpectedPayoffs P F Z N := by
  have atStop (T : Ω → ℕ) (hb : ∀ ω, T ω ≤ N) :
      (fun ω => X (T ω) ω) = fun ω => Z (T ω) ω :=
    funext (fun ω => congrFun (he (T ω) (hb ω)) ω)
  refine ⟨atStop, ?_⟩
  ext v
  constructor
  · rintro ⟨T,hs,hb,rfl⟩
    exact ⟨T,hs,hb,congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) (atStop T hb)⟩
  · rintro ⟨T,hs,hb,rfl⟩
    exact ⟨T,hs,hb,congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) (atStop T hb).symm⟩

theorem source_martingale_all_stops_optimal (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (N : ℕ) (hX : Martingale X F P) :
    let V := snellSourceExpectedPayoffs P F X N
    V = {∫ ω, X 0 ω ∂P} ∧ sSup V = (∫ ω, X 0 ω ∂P) ∧
    (∀ T : Ω → ℕ, (∀ n, MeasurableSet[F n] {ω | T ω ≤ n}) → (∀ ω, T ω ≤ N) →
      (∫ ω, X (T ω) ω ∂P) = (∫ ω, X 0 ω ∂P) ∧ (∫ ω, X (T ω) ω ∂P) = sSup V) ∧
    (∀ n : ℕ, MeasurableSet[F n] {_ω : Ω | (0 : ℕ) ≤ n}) ∧
    (∀ _ : Ω, 0 ≤ N) ∧ (∫ ω, X 0 ω ∂P) = sSup V := by
  intro V
  have hs0 (n : ℕ) : MeasurableSet[F n] {_ω : Ω | (0 : ℕ) ≤ n} := by simp
  have hset : V = {∫ ω, X 0 ω ∂P} := by
    ext v
    constructor
    · rintro ⟨T,hs,hb,rfl⟩
      exact (bounded_stopping_integral_eq P F X hX T hs N (ae_of_all P hb)).2
    · rintro (rfl : v = _)
      exact ⟨fun _ => 0, hs0, fun _ => Nat.zero_le N, rfl⟩
  have hsup : sSup V = _ := hset ▸ csSup_singleton _
  refine ⟨hset, hsup, ?_, hs0, fun _ => Nat.zero_le N, hsup.symm⟩
  intro T hs hb
  have he := bounded_stopping_integral_eq P F X hX T hs N (ae_of_all P hb)
  exact ⟨he.2, he.2.trans hsup.symm⟩

end ProSto.Martingales
