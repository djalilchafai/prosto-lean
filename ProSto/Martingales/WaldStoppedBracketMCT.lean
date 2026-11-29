import ProSto.Martingales.WaldStoppedBracket

/-! The monotone-convergence step in the source proof of Wald's formulas. -/
open MeasureTheory Filter
open scoped Topology BigOperators
namespace ProSto.Martingales

theorem wald_stoppedProcess_tendsto {Ω : Type*} (B : ℕ → Ω → ℝ)
    {T : Ω → WithTop ℕ} {ω : Ω} (hT : T ω ≠ ⊤) :
    Tendsto (fun n => stoppedProcess B T n ω) atTop (𝓝 (stoppedValue B T ω)) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hT
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop t] with n hn
  exact (stoppedProcess_eq_of_ge (u := B) (i := n) (by rw [← ht]; exact_mod_cast hn)).symm

theorem wald_stopped_bracket_monotone {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) :
    ∀ᵐ ω ∂μ, Monotone (fun n => stoppedProcess (obliqueBracket ℱ μ M) T n ω) := by
  filter_upwards [obliqueBracket_increasing_and_nonneg_ae ℱ M] with ω hω
  intro i j hij
  change stoppedProcess (obliqueBracket ℱ μ M) T i ω ≤ stoppedProcess (obliqueBracket ℱ μ M) T j ω
  by_cases hj : (j : WithTop ℕ) ≤ T ω
  · rw [stoppedProcess_eq_of_le (u := obliqueBracket ℱ μ M) (i := j) hj,
      stoppedProcess_eq_of_le (u := obliqueBracket ℱ μ M) (i := i)
        ((show (i : WithTop ℕ) ≤ (j : WithTop ℕ) by exact_mod_cast hij).trans hj)]
    exact hω.1 hij
  · rw [stoppedProcess_eq_of_ge (u := obliqueBracket ℱ μ M) (i := j) (le_of_not_ge hj)]
    by_cases hi : (i : WithTop ℕ) ≤ T ω
    · rw [stoppedProcess_eq_of_le (u := obliqueBracket ℱ μ M) (i := i) hi]
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) (le_of_not_ge hj))
      rw [← ht] at hi ⊢
      change obliqueBracket ℱ μ M i ω ≤ obliqueBracket ℱ μ M t ω
      exact hω.1 (by simpa only [Nat.cast_withTop, WithTop.coe_le_coe] using hi)
    · rw [stoppedProcess_eq_of_ge (u := obliqueBracket ℱ μ M) (i := i) (le_of_not_ge hi)]

theorem wald_stopped_bracket_le_terminal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    {T : Ω → WithTop ℕ} (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤) (n : ℕ) :
    stoppedProcess (obliqueBracket ℱ μ M) T n ≤ᵐ[μ]
      stoppedValue (obliqueBracket ℱ μ M) T := by
  filter_upwards [wald_stopped_bracket_monotone ℱ M T, hTfin] with ω hm ht
  exact ge_of_tendsto (wald_stoppedProcess_tendsto (obliqueBracket ℱ μ M) ht)
    ((eventually_ge_atTop n).mono fun k hk => hm hk)

theorem wald_integrable_finite_bracket {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (n : ℕ) :
    Integrable (obliqueBracket ℱ μ M n) μ := by
  convert integrable_finsetSum (Finset.range n) (fun k _ =>
      (integrable_condExp : Integrable (obliqueBracketIncrement ℱ μ M k) μ)) using 1
  ext ω
  simp [obliqueBracket, obliqueBracketIncrement]

theorem wald_stopped_bracket_mct {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    Tendsto (fun n => ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ)
      atTop (𝓝 (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ)) := by
  apply integral_tendsto_of_tendsto_of_monotone
    (fun n => (wald_integrable_finite_bracket ℱ (stoppedProcess M T) n).congr
      (wald_stopped_bracket ℱ M hL2 hT n)) hBracket
    (wald_stopped_bracket_monotone ℱ M T)
  filter_upwards [hTfin] with ω hω
  exact wald_stoppedProcess_tendsto (obliqueBracket ℱ μ M) hω

end ProSto.Martingales
