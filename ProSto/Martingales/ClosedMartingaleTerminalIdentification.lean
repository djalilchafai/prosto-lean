import ProSto.Martingales.StoppingUIMartingaleLimitBridge

/-!
# Terminal identification for closed martingales

Source: `ch-martingales.tex:marfer`, lines 2320–2331. Starting from
conditions (i) and (ii), derive closure by the limit through conditional
expectation, identify set integrals on the union of the finite sigma algebras,
and extend by the monotone-class argument. This stage does not claim that
uniform integrability alone yields the convergence assumptions.
-/

open MeasureTheory Filter
open scoped Topology

namespace ProSto.Martingales

/-- The source's monotone-class extension from the union of the filtration.
Only integrability and equality of the finite-level event integrals enter. -/
theorem closedMartingale_setIntegral_eq_terminal
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X L : Ω → ℝ) (hX : Integrable X μ) (hL : Integrable L μ)
    (hFinite : ∀ n A, MeasurableSet[ℱ n] A →
      ∫ ω in A, X ω ∂μ = ∫ ω in A, L ω ∂μ)
    (A : Set Ω) (hA : MeasurableSet[⨆ n, ℱ n] A) :
    ∫ ω in A, X ω ∂μ = ∫ ω in A, L ω ∂μ := by
  have hle : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  have hpi : IsPiSystem {s | ∃ n, MeasurableSet[ℱ n] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _
      (fun n => (ℱ n).isPiSystem_measurableSet) (fun _ _ => ℱ.mono)
  induction A, hA using MeasurableSpace.induction_on_inter
      (MeasurableSpace.measurableSpace_iSup_eq ℱ) hpi with
  | empty => simp
  | basic A hA =>
      obtain ⟨n, hn⟩ := hA
      exact hFinite n A hn
  | compl A hA ih =>
      rw [setIntegral_compl (hle _ hA) hX, setIntegral_compl (hle _ hA) hL, ih]
      have hWhole := hFinite 0 Set.univ MeasurableSet.univ
      simpa only [setIntegral_univ] using congrArg
        (fun r : ℝ => r - ∫ ω in A, L ω ∂μ) hWhole
  | iUnion f hf hfmeas ih =>
      rw [integral_iUnion (fun n => hle _ (hfmeas n)) hf hX.integrableOn,
        integral_iUnion (fun n => hle _ (hfmeas n)) hf hL.integrableOn]
      exact tsum_congr ih

/-- The terminal identity of `marfer`, from conditions (i) and (ii).
The terminal variable's finite-level representation and terminal-sigma-algebra
measurability are derived from the two convergence hypotheses. -/
theorem closedMartingale_terminal_ae_eq_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (X L : Ω → ℝ) (hX : Integrable X μ) (hL : Integrable L μ)
    (hClosed : ∀ n, μ[X | ℱ n] =ᵐ[μ] M n)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) :
    μ[X | ⨆ n, ℱ n] =ᵐ[μ] L := by
  have hLimitClosed := stoppingUI_terminal_closed_of_L1_limit μ ℱ M hM L hL hL1
  have hLmeas := stoppingUI_terminal_aestronglyMeasurable μ ℱ M
    hM.stronglyAdapted L hAE
  have hFinite : ∀ n A, MeasurableSet[ℱ n] A →
      ∫ ω in A, X ω ∂μ = ∫ ω in A, L ω ∂μ := by
    intro n A hA
    calc
      ∫ ω in A, X ω ∂μ = ∫ ω in A, μ[X | ℱ n] ω ∂μ :=
        (setIntegral_condExp (ℱ.le n) hX hA).symm
      _ = ∫ ω in A, M n ω ∂μ :=
        setIntegral_congr_ae ((ℱ.le n) _ hA) (by
          filter_upwards [hClosed n] with ω hω _ using hω)
      _ = ∫ ω in A, μ[L | ℱ n] ω ∂μ :=
        setIntegral_congr_ae ((ℱ.le n) _ hA) (by
          filter_upwards [hLimitClosed n] with ω hω _ using hω.symm)
      _ = ∫ ω in A, L ω ∂μ := setIntegral_condExp (ℱ.le n) hL hA
  have hle : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  exact (ae_eq_condExp_of_forall_setIntegral_eq hle hX
    (fun A _ _ => hL.integrableOn)
    (fun A hA _ => (closedMartingale_setIntegral_eq_terminal μ ℱ X L hX hL
      hFinite A hA).symm) hLmeas).symm

end ProSto.Martingales
