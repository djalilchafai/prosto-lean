import ProSto.Brownian.BmpropUnboundedPaths
import ProSto.Brownian.BmpropSmallTimeInfAssembly

/-!
# Source-facing assembly of Brownian unboundedness

Source: `ch-brownien.tex:656–690`, proof of `bmprop` (ii)–(iii). The preceding
module takes the probability-one conclusions from (ii) as explicit inputs.
This wrapper supplies them from the course's filtration/adaptation and
Blumenthal zero-one interfaces, first for `B` and then by applying (ii) to
`-B`. The interval `[0,bmpropTime 0]` is exactly `[0,1]`, so the raw
small-time intersections imply the two unit-interval premises required by
the scaling assembly.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The source-facing `bmprop` (iii) conclusion. Item (ii) is instantiated
from the filtration assumptions for both `B` and `-B`; the resulting global
supremum, infimum, limsup and liminf statements hold on one full-measure set. -/
theorem bmprop_unboundedPaths_source
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ t, Measurable[F t] (B t))
    (hZeroOne : ∀ E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plusAll F] E → P E = 0 ∨ P E = 1) :
    ∀ᵐ ω ∂P,
      bmpropGlobalSupremum (B := B) ω = ⊤ ∧
      bmpropGlobalInfimum (B := B) ω = ⊥ ∧
      bmpropGlobalSupremum (B := B) ω =
        Filter.limsup (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop ∧
      bmpropGlobalInfimum (B := B) ω =
        Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop := by
  have hAmbient : ∀ t, Measurable (B t) := fun t =>
    Measurable.mono (hadapt t) (F.le t) le_rfl
  have hSupIntersection := probability_bmpropRawIntersection_eq_one
    P brownian F hadapt hZeroOne
  have hInfIntersection := probability_bmpropRawInfimumIntersection_eq_one
    P brownian F hadapt hZeroOne
  have hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1 := by
    have hsubset : (⋂ n, bmpropRawSupremumEvent (B := B) n) ⊆
        positivePathSupremumEvent (B := B) 1 := by
      intro ω hω
      simp only [Set.mem_iInter] at hω
      have h0 := hω 0
      simpa [bmpropRawSupremumEvent, bmpropTime] using h0
    have hge : 1 ≤ P (positivePathSupremumEvent (B := B) 1) := by
      calc
        1 = P (⋂ n, bmpropRawSupremumEvent (B := B) n) := hSupIntersection.symm
        _ ≤ P (positivePathSupremumEvent (B := B) 1) := measure_mono hsubset
    have hle : P (positivePathSupremumEvent (B := B) 1) ≤ 1 := by
      calc
        P (positivePathSupremumEvent (B := B) 1) ≤ P Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact le_antisymm hle hge
  have hNegIntersection :
      P (⋂ n, bmpropRawSupremumEvent (B := fun t ω => -B t ω) n) = 1 := by
    rw [bmpropNegSupIntersection_eq_infIntersection (B := B)]
    exact hInfIntersection
  have hNegUnitSupPositive :
      P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) = 1 := by
    have hsubset :
        (⋂ n, bmpropRawSupremumEvent (B := fun t ω => -B t ω) n) ⊆
          positivePathSupremumEvent (B := fun t ω => -B t ω) 1 := by
      intro ω hω
      simp only [Set.mem_iInter] at hω
      have h0 := hω 0
      simpa [bmpropRawSupremumEvent, bmpropTime] using h0
    have hge : 1 ≤ P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) := by
      calc
        1 = P (⋂ n, bmpropRawSupremumEvent (B := fun t ω => -B t ω) n) :=
          hNegIntersection.symm
        _ ≤ P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) :=
          measure_mono hsubset
    have hle : P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) ≤ 1 := by
      calc
        P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) ≤ P Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact le_antisymm hle hge
  exact bmprop_globalSupInf_and_limsup_liminf_ae brownian hAmbient
    hUnitSupPositive hNegUnitSupPositive

end ProSto.Brownian
