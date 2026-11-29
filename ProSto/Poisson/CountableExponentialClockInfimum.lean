import ProSto.Poisson.CountableExponentialClockWinnerDistribution

/-!
# The attained infimum of a countable clock family

Source: the countable `exp-compet` argument, `ch-poisson.tex`,
lines 1853–1867. The infimum is formed in `ℝ≥0∞` from the clipped values
`ENNReal.ofReal (V i ω)`. The pointwise attainment statement is separate from
the probabilistic argument that a strict winner exists almost surely.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- The infimum of all clock values after embedding them in `ℝ≥0∞`. -/
noncomputable def countableClockMinimumENNReal {Ω : Type*}
    (V : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ i, ENNReal.ofReal (V i ω)

/-- A strict winner attains the infimum of the ENNReal clock values. -/
theorem countableClockMinimumENNReal_eq_of_strictWinner
    {Ω : Type*} (V : ℕ → Ω → ℝ) (ω : Ω) (z : ℕ)
    (hz : ω ∈ countableStrictWinnerEvent V z) :
    countableClockMinimumENNReal V ω = ENNReal.ofReal (V z ω) := by
  apply le_antisymm
  · exact iInf_le (fun i => ENNReal.ofReal (V i ω)) z
  · apply le_iInf
    intro j
    by_cases hj : j = z
    · subst j
      rfl
    · exact ENNReal.ofReal_le_ofReal (le_of_lt (hz j hj))

/-- Almost surely there is a unique strict winning index, and the ENNReal
infimum is attained at that index. No assumption of pointwise nonnegativity
is needed for this clipped-infimum identity. -/
theorem countableClockMinimumENNReal_attained_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃! z, ω ∈ countableStrictWinnerEvent V z ∧
      countableClockMinimumENNReal V ω = ENNReal.ofReal (V z ω) := by
  filter_upwards [countable_strict_winner_exists_ae P rates V
    hRates hRatesSummable hLaw hMeas hIndep] with ω hω
  obtain ⟨z, hz⟩ := hω
  refine ⟨z, ⟨hz, countableClockMinimumENNReal_eq_of_strictWinner V ω z hz⟩, ?_⟩
  intro z' hz'
  exact countableStrictWinner_unique V ω z' z hz'.1 hz

end ProSto.Poisson
