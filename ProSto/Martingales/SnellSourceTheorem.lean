import ProSto.Martingales.SnellOptimality
import ProSto.Martingales.SnellMinimality

/-!
# The complete finite-horizon Snell envelope theorem

Source: `ch-martingales.tex:snell`, all four numbered clauses. Every clause
uses the same backward envelope and its actual first contact time. The
supremum ranges over the original bounded stopping times, and its attainment
is proved rather than supplied as an input.
-/
open MeasureTheory
noncomputable section
namespace ProSto.Martingales

/-- Expected payoffs of all stopping times bounded by the source horizon. -/
def snellSourceExpectedPayoffs
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ) : Set ℝ :=
  {v | ∃ T : Ω → ℕ, (∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n}) ∧
    (∀ ω, T ω ≤ N) ∧ v = ∫ ω, X (T ω) ω ∂μ}

/-- Full source Snell theorem from adaptedness and integrability alone. -/
theorem snell_full_source_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ha : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (X n))
    (hi : ∀ n, n ≤ N → Integrable (X n) μ) :
    let Y := snellBackwardValue μ ℱ X N
    let T := snellFirstContactTime μ ℱ X N
    Y N = X N ∧
    (∀ n, n < N → Y n = fun ω => max (X n ω) (μ[Y (n + 1) | ℱ n] ω)) ∧
    Supermartingale Y ℱ μ ∧
    (∀ n, n ≤ N → ∀ ω, X n ω ≤ Y n ω) ∧
    (∀ Z : ℕ → Ω → ℝ, Supermartingale Z ℱ μ →
      (∀ n, n ≤ N → X n ≤ᵐ[μ] Z n) → ∀ n, n ≤ N → Y n ≤ᵐ[μ] Z n) ∧
    (∀ ω, T ω ≤ N ∧ Y (T ω) ω = X (T ω) ω ∧
      ∀ n, n < T ω → Y n ω ≠ X n ω) ∧
    (∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n}) ∧
    Martingale (fun n ω => Y (min n (T ω)) ω) ℱ μ ∧
    IsGreatest (snellSourceExpectedPayoffs μ ℱ X N) (∫ ω, Y 0 ω ∂μ) ∧
    (∫ ω, Y 0 ω ∂μ) = sSup (snellSourceExpectedPayoffs μ ℱ X N) ∧
    (∫ ω, Y 0 ω ∂μ) = (∫ ω, X (T ω) ω ∂μ) ∧
    (∫ ω, X (T ω) ω ∂μ) = (∫ ω, Y (T ω) ω ∂μ) := by
  classical
  let Y := snellBackwardValue μ ℱ X N
  let T := snellFirstContactTime μ ℱ X N
  have hend : Y N = X N := snellBackwardValue_eq_after μ ℱ X N N le_rfl
  have hmin (ω : Ω) : T ω ≤ N ∧ Y (T ω) ω = X (T ω) ω ∧
      ∀ n, n < T ω → Y n ω ≠ X n ω := by
    have hex : ∃ n, Y n ω = X n ω := ⟨N, congrFun hend ω⟩
    have hT : T ω = Nat.find hex := rfl
    rw [hT]
    exact ⟨Nat.find_min' hex (congrFun hend ω), Nat.find_spec hex,
      fun n hn => Nat.find_min hex hn⟩
  have hstop := snellFirstContactTime_isStoppingTime μ ℱ X N ha hi
  have hopt := snell_first_contact_optimal μ ℱ X N ha hi
  have hgreat : IsGreatest (snellSourceExpectedPayoffs μ ℱ X N) (∫ ω, Y 0 ω ∂μ) := by
    constructor
    · exact ⟨T, hstop, fun ω => (hmin ω).1, hopt.1.symm⟩
    · rintro v ⟨S, hs, hb, rfl⟩
      exact (hopt.2.2 S hs hb).2
  refine ⟨hend, ?_, snellBackwardValue_supermartingale μ ℱ X N ha hi,
    snellBackwardValue_majorizes μ ℱ X N, ?_, hmin, hstop,
    snell_stopped_process_is_martingale μ ℱ X N ha hi,
    hgreat, hgreat.csSup_eq.symm, hopt.1.symm, ?_⟩
  · exact fun n hn => snellBackwardValue_eq_before μ ℱ X N n hn
  · intro Z hz hZX
    exact snellBackwardValue_le_supermartingale_majorant μ ℱ X Z N hi
      (fun n _ => hz.integrable n) (fun n _ => hz.2.1 n (n + 1) (Nat.le_succ n)) hZX
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ω => (hmin ω).2.1.symm)

end ProSto.Martingales
