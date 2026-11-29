import ProSto.Martingales.SourceCasinoFairStrategies

/-! ch-martingales.tex lines 452–454: modelling games of chance by martingales "conduit en
particulier à démontrer l'inexistence de stratégies gagnantes".  In the casino model of the
following lines (iid fair payoffs `-1` or `r`, predictable stakes, exit at a stopping time
bounded by a deterministic horizon), no strategy wins: the final fortune cannot be
a.s. nonnegative and positive with positive probability. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem source_no_winning_strategy (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n))
    (r : ℝ) (hr : 1 < r) (hs : ∀ n, ∀ᵐ ω ∂P, Z n ω = -1 ∨ Z n ω = r)
    (hind : iIndepFun Z P) (hmean : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (H : ℕ → Ω → ℝ) (hp : IsStronglyPredictable (simpleWalkIncrementFiltration Z hm) H)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (simpleWalkIncrementFiltration Z hm) T)
    (hTb : ∃ N : ℕ, ∀ᵐ ω ∂P, T ω ≤ N) :
    let M := discreteTransform H (simpleWalkPath Z)
    (∫ ω, stoppedValue M T ω ∂P) = 0 ∧
    ¬ ((∀ᵐ ω ∂P, 0 ≤ stoppedValue M T ω) ∧ 0 < P {ω | 0 < stoppedValue M T ω}) := by
  intro M
  obtain ⟨hint, hzero⟩ :=
    (source_casino_fair_strategy P Z hm r hr hs hind hmean H hp).2.2.2.2.2.2 T hT hTb
  refine ⟨hzero, ?_⟩
  rintro ⟨hnn, hpos⟩
  have hae : stoppedValue M T =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  have : P {ω | 0 < stoppedValue M T ω} = 0 := by
    apply measure_mono_null (t := {ω | stoppedValue M T ω ≠ 0})
    · intro ω h; exact (ne_of_gt h)
    · exact ae_iff.mp hae
  rw [this] at hpos
  exact lt_irrefl _ hpos

end ProSto.Martingales
