import ProSto.Martingales.StoppingUISampling

/-!
# The raw stopped process is a sampled martingale

Source: the final clause of `stoppingui`, `ch-martingales.tex:2356–2364`.
The preceding module constructs a martingale of conditional-expectation
versions whose coordinates agree almost surely with `M_{Tₙ}`. Here the source's
terminal measurable representative is kept explicit, so the raw stopped values
are strongly measurable in their stopped sigma algebras and the tower argument
proves the martingale identity directly.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- For an increasing sequence of stopping times, the raw stopped process is
adapted to the sampled filtration and satisfies its martingale conditional
identities. The source limit `Mlimit` is assumed integrable and measurable in
`F∞`, and the closed-martingale identities `Mₙ=E[Mlimit|Fₙ]` are explicit. -/
theorem stoppingUI_raw_sampled_process_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (Mlimit : Ω → ℝ)
    (hLimitInt : Integrable Mlimit μ)
    (hLimitMeas : Measurable[⨆ n, ℱ n] Mlimit)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n)
    (T : ℕ → Ω → WithTop ℕ)
    (hT : ∀ n, IsStoppingTime ℱ (T n))
    (hIncreasing : ∀ n ω, T n ω ≤ T (n + 1) ω) :
    Martingale
      (fun n ω => stoppingUIValue M Mlimit (T n) ω)
      (stoppingUISampledFiltration ℱ T hT hIncreasing) μ := by
  let ℱT := stoppingUISampledFiltration ℱ T hT hIncreasing
  constructor
  · intro n
    exact (stoppingUIValue_measurable ℱ M hM.1 Mlimit hLimitMeas
      (T n) (hT n)).stronglyMeasurable
  · intro i j hij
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
    have hI : μ[Mlimit | (hT i).measurableSpace] =ᵐ[μ]
        stoppingUIValue M Mlimit (T i) :=
      stoppingUIValue_ae_eq_condExp_of_adapted μ ℱ M hM.1 Mlimit
        hLimitMeas (T i) (hT i) hLimitInt hClosed
    have hJ : μ[Mlimit | (hT j).measurableSpace] =ᵐ[μ]
        stoppingUIValue M Mlimit (T j) :=
      stoppingUIValue_ae_eq_condExp_of_adapted μ ℱ M hM.1 Mlimit
        hLimitMeas (T j) (hT j) hLimitInt hClosed
    have hLe : (hT i).measurableSpace ≤ (hT j).measurableSpace :=
      (hT i).measurableSpace_mono (hT j) (hTimeMono i j hij)
    have hFJ : (hT j).measurableSpace ≤ mΩ := (hT j).measurableSpace_le
    have hTower : μ[μ[Mlimit | (hT j).measurableSpace] | (hT i).measurableSpace]
        =ᵐ[μ] μ[Mlimit | (hT i).measurableSpace] :=
      condExp_condExp_of_le hLe hFJ
    change μ[stoppingUIValue M Mlimit (T j) | ℱT i] =ᵐ[μ]
      stoppingUIValue M Mlimit (T i)
    calc
      μ[stoppingUIValue M Mlimit (T j) | (hT i).measurableSpace] =ᵐ[μ]
          μ[μ[Mlimit | (hT j).measurableSpace] | (hT i).measurableSpace] :=
        condExp_congr_ae hJ.symm
      _ =ᵐ[μ] μ[Mlimit | (hT i).measurableSpace] := hTower
      _ =ᵐ[μ] stoppingUIValue M Mlimit (T i) := hI

end ProSto.Martingales
