import ProSto.Martingales.DoobMaximalInfiniteLp

/-!
# The maximal process and the `Lᵖ` boundedness criterion

Source: `ch-martingales.tex`, the final consequence of `doobmaxineq` (ii),
lines 1512–1517. Since a real supremum need not exist on every sample path,
`doobSupENN` first records the pathwise supremum in `ℝ≥0∞`; its `toReal` value
is the real-valued representative whenever that extended supremum is finite.
The equivalence below states the source's `Lᵖ` criterion in terms of the
corresponding extended moments, so it remains meaningful on exceptional paths.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

noncomputable section

/-- Extended nonnegative running supremum of a nonnegative process. -/
def doobSupENN {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (max 0 (X n ω))

/-- Real-valued representative of the extended running supremum. It agrees
with the ordinary real supremum on paths where the process is bounded above. -/
def doobSupReal {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (doobSupENN X ω).toReal

/-- On a bounded path, the real representative is exactly the supremum of
the process. This uses `toReal_iSup` and the course's nonnegativity. -/
theorem doobSupReal_eq_iSup_of_bddAbove
    {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω)
    (hX : ∀ n, 0 ≤ X n ω)
    (_hbounded : BddAbove (Set.range fun n => X n ω)) :
    doobSupReal X ω = ⨆ n, X n ω := by
  rw [doobSupReal, doobSupENN, ENNReal.toReal_iSup]
  · simp [hX]
  · intro n
    exact ENNReal.ofReal_ne_top

/-- Supremum of the terminal `p`th moments, represented as an extended
nonnegative number. -/
def doobTerminalMomentsSupENN
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ n, ∫⁻ ω, ENNReal.ofReal (max 0 (X n ω) ^ p) ∂μ

/-- Extended `p`th moment of the running supremum, written as the integral
of the increasing supremum of the finite-maximum moments. -/
def doobRunningSupMomentENN
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ n, ENNReal.ofReal
    (max 0 (doobFiniteMaximum X n ω) ^ p) ∂μ

/-- The course's bounded-in-`Lᵖ` and dominated-in-`Lᵖ` criteria are equivalent
for a nonnegative submartingale. `doobRunningSupMomentENN` is the extended
moment of `X* = supₙ Xₙ`; on bounded paths `doobSupReal` is the ordinary real
supremum. -/
theorem doob_bounded_iff_running_sup_inLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) :
    doobTerminalMomentsSupENN μ X p < ∞ ↔
      doobRunningSupMomentENN μ X p < ∞ := by
  have hp0 : 0 < p := by linarith
  have hbounds := doob_maximal_infinite_rpow_bounds μ ℱ X hX hXnonneg p hp
  have hterminal : doobTerminalMomentsSupENN μ X p =
      ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
    unfold doobTerminalMomentsSupENN
    apply iSup_congr
    intro n
    apply lintegral_congr_ae
    filter_upwards [hXnonneg n] with ω hω
    have hx : 0 ≤ X n ω := hω
    rw [max_eq_right hx]
  have hrunning : doobRunningSupMomentENN μ X p =
      ∫⁻ ω, ⨆ n, ENNReal.ofReal
        (max 0 (doobFiniteMaximum X n ω) ^ p) ∂μ := by
    rfl
  rw [hterminal, hrunning]
  constructor
  · intro hfinite
    have hright := hbounds.2
    have hcoef : ENNReal.ofReal ((p / (p - 1)) ^ p) < ∞ := ENNReal.ofReal_lt_top
    have hprod : ENNReal.ofReal ((p / (p - 1)) ^ p) *
        (⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) < ∞ :=
      ENNReal.mul_lt_top hcoef hfinite
    exact lt_of_le_of_lt hright hprod
  · intro hfinite
    exact lt_of_le_of_lt hbounds.1 hfinite

end
end ProSto.Martingales
