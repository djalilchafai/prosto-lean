import ProSto.Brownian.BmpropUnboundedPathsSourceAssembly
import ProSto.Brownian.BmpropBlumenthalZeroOneAEModification

/-!
# Unbounded Brownian paths with the zero-one input instantiated

Source: `ch-brownien.tex:615–690`. This wrapper chooses the natural filtration
of the Brownian process. For an event in its `F₀₊`, it applies the already
formalized AE Blumenthal factorization with `εₙ = 1/(n+1)`, converts that
factorization to the zero-one alternative, and invokes the source-facing
unbounded-path assembly for both `B` and `-B`. Ambient measurability of the
coordinates remains an explicit input: `IsBrownianReal` supplies only AE
measurability in the general probability-space interface.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- For the natural Brownian filtration, the zero-one alternative follows
from the AE self-factorization theorem at the source sequence
`εₙ = 1/(n+1)`. -/
theorem bmprop_natural_F0plus_zero_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (A : Set Ω)
    (hA : MeasurableSet[bmpropF0plus
      (MeasureTheory.Filtration.natural B
        (fun t => (hadapt t).stronglyMeasurable))] A) :
    P A = 0 ∨ P A = 1 := by
  have hεTendsto : Filter.Tendsto (fun n => (bmpropTime n : ℝ))
      Filter.atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
        Filter.atTop (𝓝 (0 : ℝ))) using 1
    funext n
    simp only [bmpropTime]
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_num [Nat.cast_add]
  have hFactor := bmprop_F0plus_event_zero_one_ae brownian hadapt
    bmpropTime hεTendsto bmpropTime_pos A hA
  have hProbabilityBound : P A ≤ 1 := by
    calc
      P A ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hFinite : P A ≠ ∞ := by
    intro htop
    rw [htop] at hProbabilityBound
    exact (not_le_of_gt ENNReal.one_lt_top) hProbabilityBound
  have hRealFactor : (P A).toReal = (P A).toReal * (P A).toReal := by
    have h := congrArg ENNReal.toReal hFactor
    simpa only [ENNReal.toReal_mul] using h
  have hProduct : (P A).toReal * (1 - (P A).toReal) = 0 := by
    nlinarith [hRealFactor]
  rcases mul_eq_zero.mp hProduct with hzero | hone
  · have htoRealZero : (P A).toReal = 0 := hzero
    have hzeroCases := (ENNReal.toReal_eq_zero_iff (P A)).mp htoRealZero
    rcases hzeroCases with hzero | htop
    · exact Or.inl hzero
    · exact (hFinite htop).elim
  · have hrealOne : (P A).toReal = 1 := by linarith
    exact Or.inr ((ENNReal.toReal_eq_one_iff (P A)).mp hrealOne)

/-- Source-facing `bmprop` (iii) for the natural Brownian filtration. The
zero-one alternative is discharged from the preceding AE Blumenthal theorem,
so it is no longer a separate hypothesis; coordinate measurability remains
explicit. -/
theorem bmprop_unboundedPaths_natural
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P,
      bmpropGlobalSupremum (B := B) ω = ⊤ ∧
      bmpropGlobalInfimum (B := B) ω = ⊥ ∧
      bmpropGlobalSupremum (B := B) ω =
        Filter.limsup (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop ∧
      bmpropGlobalInfimum (B := B) ω =
        Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop := by
  let hStrong : ∀ t, StronglyMeasurable (B t) := fun t =>
    (hadapt t).stronglyMeasurable
  let F : MeasureTheory.Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
    MeasureTheory.Filtration.natural B hStrong
  have hNaturalAdapted : ∀ t, Measurable[F t] (B t) := by
    intro t
    have hComap : MeasurableSpace.comap (B t) inferInstance ≤ F t := by
      dsimp [F, MeasureTheory.Filtration.natural]
      exact le_iSup_of_le t (le_iSup_of_le (show t ≤ t from le_rfl) le_rfl)
    exact Measurable.mono (comap_measurable (B t)) hComap le_rfl
  have hZeroOne : ∀ A, @MeasurableSet Ω ‹MeasurableSpace Ω› A →
      MeasurableSet[bmpropF0plusAll F] A → P A = 0 ∨ P A = 1 := by
    intro A hMeas hAall
    have hA : MeasurableSet[bmpropF0plus F] A := by
      rw [bmpropF0plus_eq_all F]
      exact hAall
    exact bmprop_natural_F0plus_zero_one brownian hadapt A hA
  exact bmprop_unboundedPaths_source P brownian F hNaturalAdapted hZeroOne

end ProSto.Brownian
