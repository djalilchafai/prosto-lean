import ProSto.Martingales.StoppingUIMartingaleLimitBridge

/-!
# The stopping-time tower and sampled martingale

Source: `ch-martingales.tex:2399–2400` and the conclusion of `stoppingui`
at lines 2362–2364. The first result follows the displayed tower argument:
`F_S ≤ F_T`, then conditional expectation of the already established stopped
identity. For a sequence of increasing stopping times, the conditional
expectations `E[M∞ | F_{Tₙ}]` form a martingale; each is almost surely equal to
the stopped value `M_{Tₙ}` by the integrated stopping-UI result. This version
statement avoids assuming that the stopped sigma algebras are complete.
-/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Martingales

/-- The filtration observed at a sequence of increasing stopping times. -/
noncomputable def stoppingUISampledFiltration
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ)
    (T : ℕ → Ω → WithTop ℕ)
    (hT : ∀ n, IsStoppingTime ℱ (T n))
    (hIncreasing : ∀ n ω, T n ω ≤ T (n + 1) ω) : Filtration ℕ mΩ where
  seq n := (hT n).measurableSpace
  mono' := by
    intro i j hij
    have hTimeMono (i j : ℕ) (hij : i ≤ j) : T i ≤ T j := by
      induction j with
      | zero =>
          have hi : i = 0 := by omega
          subst i
          exact fun _ => le_rfl
      | succ j ih =>
          by_cases hle : i ≤ j
          · exact fun ω => (ih hle ω).trans (hIncreasing j ω)
          · have hi : i = j + 1 := by omega
            subst i
            exact fun _ => le_rfl
    exact (hT i).measurableSpace_mono (hT j) (hTimeMono i j hij)
  le' n := (hT n).measurableSpace_le

/-- The source tower identity for two ordered stopping times. -/
theorem stoppingUI_stopped_tower_of_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (Mlimit : Ω → ℝ)
    (hLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => M n ω) atTop (𝓝 (Mlimit ω)))
    (hLimitInt : Integrable Mlimit μ)
    (hL1 : Tendsto (fun n => eLpNorm (M n - Mlimit) 1 μ) atTop (𝓝 0))
    (S T : Ω → WithTop ℕ)
    (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hST : ∀ ω, S ω ≤ T ω) :
    μ[stoppingUIValue M Mlimit T | hS.measurableSpace] =ᵐ[μ]
      stoppingUIValue M Mlimit S := by
  have hFSleFT : hS.measurableSpace ≤ hT.measurableSpace :=
    hS.measurableSpace_mono hT hST
  have hFTle : hT.measurableSpace ≤ mΩ := hT.measurableSpace_le
  have hStopS : μ[Mlimit | hS.measurableSpace] =ᵐ[μ]
      stoppingUIValue M Mlimit S :=
    stoppingUIValue_ae_eq_condExp_of_L1_limit μ ℱ M hM Mlimit hLimit
      hLimitInt hL1 S hS
  have hStopT : μ[Mlimit | hT.measurableSpace] =ᵐ[μ]
      stoppingUIValue M Mlimit T :=
    stoppingUIValue_ae_eq_condExp_of_L1_limit μ ℱ M hM Mlimit hLimit
      hLimitInt hL1 T hT
  have hTower : μ[μ[Mlimit | hT.measurableSpace] | hS.measurableSpace] =ᵐ[μ]
      μ[Mlimit | hS.measurableSpace] :=
    condExp_condExp_of_le hFSleFT hFTle
  calc
    μ[stoppingUIValue M Mlimit T | hS.measurableSpace] =ᵐ[μ]
        μ[μ[Mlimit | hT.measurableSpace] | hS.measurableSpace] :=
      condExp_congr_ae hStopT.symm
    _ =ᵐ[μ] μ[Mlimit | hS.measurableSpace] := hTower
    _ =ᵐ[μ] stoppingUIValue M Mlimit S := hStopS

/-- Conditional expectations along increasing stopping times form a
martingale in the sampled filtration. -/
theorem stoppingUISampledConditionalExpectations_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (T : ℕ → Ω → WithTop ℕ)
    (hT : ∀ n, IsStoppingTime ℱ (T n))
    (hIncreasing : ∀ n ω, T n ω ≤ T (n + 1) ω)
    (Mlimit : Ω → ℝ) :
    Martingale
      (fun n ω => μ[Mlimit | (stoppingUISampledFiltration ℱ T hT hIncreasing) n] ω)
      (stoppingUISampledFiltration ℱ T hT hIncreasing) μ := by
  exact martingale_condExp Mlimit
    (stoppingUISampledFiltration ℱ T hT hIncreasing) μ

/-- Each member of the sampled conditional-expectation martingale is almost
surely the stopped value from the course. Thus the course's sampled process is
represented by a martingale, without adding completeness of `F_{Tₙ}`. -/
theorem stoppingUISampledConditionalExpectation_ae_eq_stoppedValue
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (Mlimit : Ω → ℝ)
    (hLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => M n ω) atTop (𝓝 (Mlimit ω)))
    (hLimitInt : Integrable Mlimit μ)
    (hL1 : Tendsto (fun n => eLpNorm (M n - Mlimit) 1 μ) atTop (𝓝 0))
    (T : ℕ → Ω → WithTop ℕ)
    (hT : ∀ n, IsStoppingTime ℱ (T n))
    (hIncreasing : ∀ n ω, T n ω ≤ T (n + 1) ω) :
    ∀ n, (fun ω =>
      μ[Mlimit | (stoppingUISampledFiltration ℱ T hT hIncreasing) n] ω) =ᵐ[μ]
        stoppingUIValue M Mlimit (T n) := by
  intro n
  exact stoppingUIValue_ae_eq_condExp_of_L1_limit μ ℱ M hM Mlimit hLimit
    hLimitInt hL1 (T n) (hT n)

end ProSto.Martingales
