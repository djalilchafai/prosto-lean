import ProSto.Martingales.SnellStoppedProcessMartingale
import ProSto.Martingales.DoobBoundedStoppingExpectation
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Optimality of the first contact time for the finite Snell envelope

Source: `ch-martingales.tex`, theorem `snell`, item (iv), lines 1037–1048.
The proof follows the displayed argument: contact gives `X T* = Y T*`,
bounded Doob stopping applied to the stopped martingale gives the expectation
at `T*`, and optional stopping for the supermartingale `Y` bounds every
bounded stopping time. The payoff is then bounded by `Y` pointwise.
-/

open MeasureTheory
open scoped MeasureTheory

namespace ProSto.Martingales

theorem snell_first_contact_optimal
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hXadapted : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (X n))
    (hXint : ∀ n, n ≤ N → Integrable (X n) μ)
    :
    (∫ ω, X (snellFirstContactTime μ ℱ X N ω) ω ∂μ) =
        ∫ ω, snellBackwardValue μ ℱ X N 0 ω ∂μ ∧
      Integrable (fun ω => X (snellFirstContactTime μ ℱ X N ω) ω) μ ∧
      ∀ (T' : Ω → ℕ), (∀ n, MeasurableSet[ℱ n] {ω | T' ω ≤ n}) →
        (∀ ω, T' ω ≤ N) →
        Integrable (fun ω => X (T' ω) ω) μ ∧
        (∫ ω, X (T' ω) ω ∂μ) ≤
          ∫ ω, snellBackwardValue μ ℱ X N 0 ω ∂μ := by
  classical
  let Tstar := snellFirstContactTime μ ℱ X N
  let Y := snellBackwardValue μ ℱ X N
  have hTstar_bound : ∀ ω, Tstar ω ≤ N := by
    intro ω
    have hex : ∃ n, Y n ω = X n ω := by
      refine ⟨N, ?_⟩
      dsimp [Y]
      rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
    have hT : Tstar ω = Nat.find hex := by
      dsimp [Tstar, snellFirstContactTime]
    rw [hT]
    apply Nat.find_min' hex
    dsimp [Y]
    rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
  have hTstar_stop := snellFirstContactTime_isStoppingTime μ ℱ X N hXadapted hXint
  have hTstar_stop' : ∀ n, MeasurableSet[ℱ n] {ω | Tstar ω ≤ n} := by
    simpa [Tstar] using hTstar_stop
  let S := snellStoppedNatValue μ ℱ X N Tstar
  have hS : Martingale S ℱ μ := by
    simpa [S, Tstar] using
      snell_stopped_process_is_martingale μ ℱ X N hXadapted hXint
  have hSDoob := bounded_stopping_integral_eq μ ℱ S hS Tstar
    hTstar_stop' N (Filter.Eventually.of_forall hTstar_bound)
  have hcontact : ∀ ω, X (Tstar ω) ω = Y (Tstar ω) ω := by
    intro ω
    have hex : ∃ n, snellBackwardValue μ ℱ X N n ω = X n ω := by
      refine ⟨N, ?_⟩
      rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
    change X (Nat.find hex) ω = snellBackwardValue μ ℱ X N (Nat.find hex) ω
    exact (Nat.find_spec hex).symm
  have hYstopInt : Integrable (fun ω => Y (Tstar ω) ω) μ := by
    have hYint := snellBackwardValue_integrable μ ℱ X N hXint
    let τ : Ω → WithTop ℕ := fun ω => (Tstar ω : WithTop ℕ)
    have hτ : IsStoppingTime ℱ τ := by
      intro n
      simpa [τ, WithTop.coe_le_coe] using hTstar_stop' n
    have hst := MeasureTheory.integrable_stoppedValue ℕ hτ hYint
      (fun ω => by
        change (Tstar ω : WithTop ℕ) ≤ (N : WithTop ℕ)
        exact_mod_cast hTstar_bound ω)
    have heq : MeasureTheory.stoppedValue Y τ = fun ω => Y (Tstar ω) ω := by
      funext ω
      change Y (τ ω).untopA ω = Y (Tstar ω) ω
      change Y (Tstar ω : WithTop ℕ).untopA ω = Y (Tstar ω) ω
      simp only [WithTop.untopA]
      congr 1
    rw [heq] at hst
    exact hst
  have hXstarInt : Integrable (fun ω => X (Tstar ω) ω) μ := by
    have hEq : (fun ω => X (Tstar ω) ω) = fun ω => Y (Tstar ω) ω := by
      funext ω
      exact hcontact ω
    rw [hEq]
    exact hYstopInt
  have hXstarEq : (∫ ω, X (Tstar ω) ω ∂μ) = ∫ ω, Y 0 ω ∂μ := by
    have hEqStop : (fun ω => X (Tstar ω) ω) = fun ω => Y (Tstar ω) ω := by
      funext ω
      exact hcontact ω
    rw [hEqStop]
    have hDoobY : (∫ ω, Y (Tstar ω) ω ∂μ) = ∫ ω, Y 0 ω ∂μ := by
      -- The stopped martingale agrees with `Y` at its stopping time.
      have hEq : (fun ω => S (Tstar ω) ω) = fun ω => Y (Tstar ω) ω := by
        funext ω
        change snellBackwardValue μ ℱ X N (min (Tstar ω) (Tstar ω)) ω =
          snellBackwardValue μ ℱ X N (Tstar ω) ω
        simp
      rw [← hEq]
      exact hSDoob.2
    exact hDoobY
  refine ⟨hXstarEq, hXstarInt, ?_⟩
  intro T' hT'stop hT'bound
  let τ' : Ω → WithTop ℕ := fun ω => (T' ω : WithTop ℕ)
  have hτ' : IsStoppingTime ℱ τ' := by
    intro n
    simpa [τ', WithTop.coe_le_coe] using hT'stop n
  have hYint := snellBackwardValue_integrable μ ℱ X N hXint
  have hYTInt : Integrable (fun ω => Y (T' ω) ω) μ := by
    have hst := MeasureTheory.integrable_stoppedValue ℕ hτ' hYint
      (fun ω => by
        change (T' ω : WithTop ℕ) ≤ (N : WithTop ℕ)
        exact_mod_cast hT'bound ω)
    have heq : MeasureTheory.stoppedValue Y τ' = fun ω => Y (T' ω) ω := by
      funext ω
      change Y (τ' ω).untopA ω = Y (T' ω) ω
      change Y (T' ω : WithTop ℕ).untopA ω = Y (T' ω) ω
      simp only [WithTop.untopA]
      congr 1
    rw [heq] at hst
    exact hst
  have hXTint : Integrable (fun ω => X (T' ω) ω) μ := by
    let Xext : ℕ → Ω → ℝ := fun n ω => X (min n N) ω
    have hXextInt : ∀ n, Integrable (Xext n) μ := by
      intro n
      exact hXint (min n N) (min_le_right _ _)
    have hst := MeasureTheory.integrable_stoppedValue ℕ hτ' hXextInt
      (fun ω => by
        change (T' ω : WithTop ℕ) ≤ (N : WithTop ℕ)
        exact_mod_cast hT'bound ω)
    have hEq : MeasureTheory.stoppedValue Xext τ' = fun ω => X (T' ω) ω := by
      funext ω
      change X (min (τ' ω).untopA N) ω = X (T' ω) ω
      have hu : (τ' ω).untopA = T' ω := by
        change (T' ω : WithTop ℕ).untopA = T' ω
        simp only [WithTop.untopA]
        exact WithTop.untopD_coe (Classical.arbitrary ℕ) (T' ω)
      rw [hu, Nat.min_eq_left (hT'bound ω)]
    rw [hEq] at hst
    exact hst
  have hXY : ∀ ω, X (T' ω) ω ≤ Y (T' ω) ω := by
    intro ω
    exact snellBackwardValue_majorizes μ ℱ X N (T' ω) (hT'bound ω) ω
  have hIntMono : (∫ ω, X (T' ω) ω ∂μ) ≤ ∫ ω, Y (T' ω) ω ∂μ :=
    integral_mono_ae hXTint hYTInt (Filter.Eventually.of_forall hXY)
  have hYsuper : Supermartingale Y ℱ μ :=
    snellBackwardValue_supermartingale μ ℱ X N hXadapted hXint
  have hNegSuper : Submartingale (fun n ω => -Y n ω) ℱ μ := hYsuper.neg
  let τ0 : Ω → WithTop ℕ := fun _ => 0
  have hτ0 : IsStoppingTime ℱ τ0 := isStoppingTime_const ℱ 0
  have h0le : τ0 ≤ τ' := by
    intro ω
    exact bot_le
  have hDoob := hNegSuper.expected_stoppedValue_mono hτ0 hτ' h0le
    (fun ω => by
      change (T' ω : WithTop ℕ) ≤ (N : WithTop ℕ)
      exact_mod_cast hT'bound ω)
  have hNegYT : (∫ ω, MeasureTheory.stoppedValue (fun n ω => -Y n ω) τ' ω ∂μ) =
      -∫ ω, Y (T' ω) ω ∂μ := by
    change (∫ ω, -(Y (τ' ω).untopA ω) ∂μ) = _
    have hu : ∀ ω, (τ' ω).untopA = T' ω := by
      intro ω
      change (T' ω : WithTop ℕ).untopA = T' ω
      simp only [WithTop.untopA]
      exact WithTop.untopD_coe (Classical.arbitrary ℕ) (T' ω)
    simp_rw [hu]
    rw [integral_neg]
  have hNegY0 : (∫ ω, MeasureTheory.stoppedValue (fun n ω => -Y n ω) τ0 ω ∂μ) =
      -∫ ω, Y 0 ω ∂μ := by
    change (∫ ω, -Y 0 ω ∂μ) = _
    rw [integral_neg]
  have hYDoob : (∫ ω, Y (T' ω) ω ∂μ) ≤ ∫ ω, Y 0 ω ∂μ := by
    rw [hNegYT, hNegY0] at hDoob
    linarith
  exact ⟨hXTint, le_trans hIntMono hYDoob⟩

end ProSto.Martingales
