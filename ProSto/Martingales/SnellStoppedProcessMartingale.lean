import ProSto.Martingales.SnellFirstContactStopping
import Mathlib.Probability.Process.Stopping

/-!
# The stopped Snell envelope is a martingale

Source: `ch-martingales.tex`, theorem `snell`, item (iii), proof lines
1021–1036. This file follows the two-event decomposition in the source: after
the first contact, the stopped process has zero increment; before contact, the
backward recursion gives `Y_n = E[Y_{n+1} | ℱ_n]`. The continuation event is
measurable at time `n`, so the conditional expectation of the stopped
increment is zero.
-/

open MeasureTheory Set
open scoped MeasureTheory

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The source's stopped Snell process, written with natural indices. -/
noncomputable def snellStoppedNatValue
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (T : Ω → ℕ) : ℕ → Ω → ℝ :=
  fun n ω => snellBackwardValue μ ℱ X N (min n (T ω)) ω

private theorem snellFirstContact_le_horizon
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ω : Ω) : snellFirstContactTime μ ℱ X N ω ≤ N := by
  let hcontact : ∃ n, snellBackwardValue μ ℱ X N n ω = X n ω := by
    refine ⟨N, ?_⟩
    rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
  have hT : snellFirstContactTime μ ℱ X N ω = Nat.find hcontact := by
    unfold snellFirstContactTime
    congr 1
  rw [hT]
  have hN : snellBackwardValue μ ℱ X N N ω = X N ω := by
    rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
  exact Nat.find_min' hcontact hN

private theorem snellStopped_increment_eq_indicator
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (T : Ω → ℕ) (n : ℕ) :
    snellStoppedNatValue μ ℱ X N T (n + 1) -
        snellStoppedNatValue μ ℱ X N T n =
      {ω | n + 1 ≤ T ω}.indicator
        (fun ω => snellBackwardValue μ ℱ X N (n + 1) ω -
          snellBackwardValue μ ℱ X N n ω) := by
  funext ω
  by_cases hT : T ω ≤ n
  · have hTnext : T ω ≤ n + 1 := by omega
    have hE : ¬ n < T ω := by omega
    simp [snellStoppedNatValue, min_eq_right hT, min_eq_right hTnext, hE]
  · have hT' : n + 1 ≤ T ω := by omega
    have hTn : n ≤ T ω := by omega
    have hE : n < T ω := by omega
    simp [snellStoppedNatValue, min_eq_left hTn, hE]

/-- After the first contact is missed, the recursion's maximum is attained by
the conditional expectation branch, exactly as in the source proof. -/
private theorem snell_value_eq_condExp_on_continuation
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N n : ℕ)
    (T : Ω → ℕ) (hTident : ∀ ω, T ω = snellFirstContactTime μ ℱ X N ω) (ω : Ω)
    (hTN : T ω ≤ N) (hnT : n + 1 ≤ T ω) :
    μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n] ω =
      snellBackwardValue μ ℱ X N n ω := by
  have hnN : n < N := by omega
  have hnoContact :
      snellBackwardValue μ ℱ X N n ω ≠ X n ω := by
    intro heq
    have hcontact : ∃ j, snellBackwardValue μ ℱ X N j ω = X j ω := by
      refine ⟨N, ?_⟩
      rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
    have hT : snellFirstContactTime μ ℱ X N ω = Nat.find hcontact := by
      unfold snellFirstContactTime
      congr 1
    have hmin := Nat.find_min' hcontact heq
    rw [hTident ω, hT] at hnT
    omega
  have hmajor := snellBackwardValue_majorizes μ ℱ X N n (by omega) ω
  have hstrict : X n ω < snellBackwardValue μ ℱ X N n ω := by
    by_contra hnot
    have heq : snellBackwardValue μ ℱ X N n ω = X n ω := by
      exact le_antisymm (le_of_not_gt hnot) hmajor
    exact hnoContact heq
  have hrec := congrFun (snellBackwardValue_eq_before μ ℱ X N n hnN) ω
  have hmax :
      max (X n ω) (μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n] ω) =
        snellBackwardValue μ ℱ X N n ω := hrec.symm
  have hle : X n ω ≤ μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n] ω := by
    by_contra hnot
    have hlt : μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n] ω < X n ω := lt_of_not_ge hnot
    rw [max_eq_left hlt.le] at hmax
    exact hnoContact hmax.symm
  rw [max_eq_right hle] at hmax
  exact hmax

/-- The stopped Snell envelope is a martingale. The proof uses the source's
two-event increment decomposition and conditional-expectation calculation,
not optional sampling. -/
theorem snell_stopped_process_is_martingale
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hXadapted : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (X n))
    (hXint : ∀ n, n ≤ N → Integrable (X n) μ) :
    Martingale
      (snellStoppedNatValue μ ℱ X N (snellFirstContactTime μ ℱ X N)) ℱ μ := by
  let Y : ℕ → Ω → ℝ := snellBackwardValue μ ℱ X N
  let T : Ω → ℕ := snellFirstContactTime μ ℱ X N
  let τ : Ω → WithTop ℕ := fun ω => (T ω : WithTop ℕ)
  let S : ℕ → Ω → ℝ := snellStoppedNatValue μ ℱ X N T
  have hY : Supermartingale Y ℱ μ := by
    dsimp [Y]
    exact snellBackwardValue_supermartingale μ ℱ X N hXadapted hXint
  have hTstopNat := snellFirstContactTime_isStoppingTime μ ℱ X N hXadapted hXint
  have hτstop : IsStoppingTime ℱ τ := by
    intro n
    simpa [τ, T, WithTop.coe_le_coe] using hTstopNat n
  have hTbound : ∀ ω, T ω ≤ N := by
    intro ω
    exact snellFirstContact_le_horizon μ ℱ X N ω
  have hYint : ∀ n, Integrable (Y n) μ := hY.2.2
  have hYS : StronglyAdapted ℱ Y := hY.1
  have hS_eq_stoppedProcess :
      S = MeasureTheory.stoppedProcess Y τ := by
    funext n ω
    change snellBackwardValue μ ℱ X N (min n (T ω)) ω =
      snellBackwardValue μ ℱ X N (min (n : WithTop ℕ) (τ ω)).untopA ω
    have hmin : (min (n : WithTop ℕ) (τ ω)).untopA = min n (T ω) := by
      dsimp [τ]
      have hcoe : min (n : WithTop ℕ) (T ω : ℕ) =
          ((min n (T ω) : ℕ) : WithTop ℕ) := (WithTop.coe_min n (T ω)).symm
      rw [hcoe]
      simp only [WithTop.untopA]
      exact WithTop.untopD_coe _ _
    rw [hmin]
  have hSadapt : StronglyAdapted ℱ S := by
    rw [hS_eq_stoppedProcess]
    exact hYS.stoppedProcess_of_discrete hτstop
  have hSint : ∀ n, Integrable (S n) μ := by
    intro n
    rw [hS_eq_stoppedProcess]
    have hproc : MeasureTheory.stoppedProcess Y τ n =
        fun ω => MeasureTheory.stoppedValue Y (fun ω => min (τ ω) n) ω := by
      funext ω
      rw [MeasureTheory.stoppedProcess_eq_stoppedValue_apply]
      congr 1
      funext ω'
      simp [min_comm]
    rw [hproc]
    exact MeasureTheory.integrable_stoppedValue ℕ (hτstop.min_const n)
      hYint (fun _ => min_le_right _ _)
  have hEmeas (n : ℕ) : MeasurableSet[ℱ n] {ω | n + 1 ≤ T ω} := by
    have hcompl : {ω | n + 1 ≤ T ω} = {ω | T ω ≤ n}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
      omega
    rw [hcompl]
    exact (hTstopNat n).compl
  have hCEcontinuation (n : ℕ) (ω : Ω) (hE : n + 1 ≤ T ω) :
      μ[Y (n + 1) | ℱ n] ω = Y n ω := by
    exact snell_value_eq_condExp_on_continuation μ ℱ X N n T
      (by intro ω; rfl) ω (hTbound ω) hE
  have hCondIncrement (n : ℕ) :
      μ[S (n + 1) - S n | ℱ n] =ᵐ[μ] 0 := by
    rw [show S (n + 1) - S n =
        {ω | n + 1 ≤ T ω}.indicator (fun ω => Y (n + 1) ω - Y n ω) from by
          dsimp [S, Y, T]
          exact snellStopped_increment_eq_indicator μ ℱ X N
            (snellFirstContactTime μ ℱ X N) n]
    have hDiffInt : Integrable (fun ω => Y (n + 1) ω - Y n ω) μ :=
      (hYint (n + 1)).sub (hYint n)
    have hCEdiff :
        μ[(fun ω => Y (n + 1) ω - Y n ω) | ℱ n] =ᵐ[μ]
          (fun ω => μ[Y (n + 1) | ℱ n] ω - Y n ω) := by
      calc
        μ[(fun ω => Y (n + 1) ω - Y n ω) | ℱ n] =ᵐ[μ]
            (fun ω => μ[Y (n + 1) | ℱ n] ω - μ[Y n | ℱ n] ω) :=
          condExp_sub (hYint (n + 1)) (hYint n) (ℱ n)
        _ =ᵐ[μ] (fun ω => μ[Y (n + 1) | ℱ n] ω - Y n ω) := by
          have hCEY : μ[Y n | ℱ n] = Y n :=
            condExp_of_stronglyMeasurable (ℱ.le n) (hYS n) (hYint n)
          rw [hCEY]
    have hIndicator := condExp_indicator hDiffInt (hEmeas n)
    calc
      μ[{ω | n + 1 ≤ T ω}.indicator (fun ω => Y (n + 1) ω - Y n ω) | ℱ n] =ᵐ[μ]
          {ω | n + 1 ≤ T ω}.indicator
            (μ[(fun ω => Y (n + 1) ω - Y n ω) | ℱ n]) := hIndicator
      _ =ᵐ[μ] 0 := by
        filter_upwards [hCEdiff] with ω hω
        by_cases hE : n + 1 ≤ T ω
        · have hE' : n < T ω := by omega
          simp [hω, hCEcontinuation n ω hE, hE']
        · have hEnot : ¬ n < T ω := by omega
          simp [hEnot]
  exact martingale_of_condExp_sub_eq_zero_nat hSadapt hSint hCondIncrement

end ProSto.Martingales
