import Mathlib.Probability.BrownianMotion.Basic

/-!
# Measurable coordinate modification for the Brownian grid argument

The course's continuous-time Doob estimate is obtained from finite grids.
On a raw probability space, `IsPreBrownianReal` supplies only a.e.
measurability of each coordinate.  This file chooses the standard measurable
representatives coordinatewise, proves that they still form a pre-Brownian
process, and records path-valued measurability.  It does not assert continuity
of this modification; on countable grids it agrees almost everywhere with the
original process.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

noncomputable section

/-- Coordinatewise measurable representative of a pre-Brownian process. -/
def brownianMeasurableModification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t : ℝ≥0) : Ω → ℝ :=
  (hB.aemeasurable t).mk (B t)

theorem measurable_brownianMeasurableModification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    Measurable (brownianMeasurableModification hB t) :=
  (hB.aemeasurable t).measurable_mk

theorem brownianMeasurableModification_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    brownianMeasurableModification hB t =ᵐ[P] B t :=
  (hB.aemeasurable t).ae_eq_mk.symm

theorem brownianMeasurableModification_isPreBrownian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsPreBrownianReal (brownianMeasurableModification hB) P := by
  apply hB.congr
  intro t
  exact (brownianMeasurableModification_ae_eq hB t).symm

theorem measurable_brownianMeasurableModification_path
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    Measurable (fun ω (t : ℝ≥0) => brownianMeasurableModification hB t ω) := by
  apply measurable_pi_iff.mpr
  intro t
  exact measurable_brownianMeasurableModification hB t

end

end ProSto.Brownian
