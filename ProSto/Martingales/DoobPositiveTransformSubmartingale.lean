import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import ProSto.Martingales.DoobPositiveSupermartingaleInverseLimit

/-!
# The bounded submartingale transform in `doobsurmartpos`

Source: `ch-martingales.tex:1732–1738`.  For a nonnegative supermartingale
`X` and a convex decreasing transform `f`, the course asserts that `Y=f(X)`
is a submartingale with values in `[0,1]`.  This module derives that assertion
by conditional Jensen on the closed convex domain `[0,∞)` and the
supermartingale inequality.  Continuity of the real extension of `f` and
nonnegativity of `X` almost surely are explicit inputs; deriving these from
the source's bijection and the source convention for a positive
supermartingale remains separate.
-/

open MeasureTheory
open scoped ProbabilityTheory

namespace ProSto.Martingales

/-- A convex decreasing transform of a nonnegative supermartingale is a
submartingale.  Conditional Jensen is applied on `[0,∞)`; the order reversal
from the decreasing transform combines with the supermartingale inequality.
The range assumptions derive the `[0,1]` bound and integrability of `Y` on a
probability space. -/
theorem convex_decreasing_transform_of_nonnegative_supermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (φ : ℝ → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXnonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (hφconvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hφanti : AntitoneOn φ (Set.Ici (0 : ℝ)))
    (hφcontinuous : Continuous φ)
    (hφrange : ∀ x, 0 ≤ x → 0 < φ x ∧ φ x ≤ 1) :
    let Y : ℕ → Ω → ℝ := fun n ω => φ (X n ω)
    Submartingale Y ℱ μ ∧
      (∀ n, 0 ≤ᵐ[μ] Y n ∧ Y n ≤ᵐ[μ] 1) := by
  dsimp
  let Y : ℕ → Ω → ℝ := fun n ω => φ (X n ω)
  have hYadapt (n : ℕ) : StronglyMeasurable[ℱ n] (Y n) := by
    exact hφcontinuous.comp_stronglyMeasurable (hX.1 n)
  have hYrange (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ Y n ω ∧ Y n ω ≤ 1 := by
    filter_upwards [hXnonneg n] with ω hω
    exact ⟨le_of_lt (hφrange (X n ω) hω).1, (hφrange (X n ω) hω).2⟩
  have hYint (n : ℕ) : Integrable (Y n) μ := by
    apply Integrable.of_bound (μ := μ)
      ((hYadapt n).mono (ℱ.le n)).aestronglyMeasurable 1
    filter_upwards [hYrange n] with ω hω
    exact abs_le.mpr ⟨by linarith, hω.2⟩
  have hYsub : Submartingale Y ℱ μ := by
    refine ⟨hYadapt, ?_, hYint⟩
    intro i j hij
    have hOrder := hX.2.1 i j hij
    have hXnonneg_ge : ∀ᵐ ω ∂μ, X j ω ∈ Set.Ici (0 : ℝ) := by
      filter_upwards [hXnonneg j] with ω hω
      exact hω
    have hJensen := hφconvex.map_condExp_le (ℱ.le i)
      ((lowerSemicontinuousOn_univ_iff.mpr hφcontinuous.lowerSemicontinuous).mono
        (Set.subset_univ _)) hXnonneg_ge isClosed_Ici
      (hX.2.2 j) (hYint j)
    have hCondNonneg : 0 ≤ᵐ[μ] μ[X j | ℱ i] :=
      condExp_nonneg (hXnonneg j)
    filter_upwards [hOrder, hJensen, hCondNonneg, hXnonneg i] with ω hOrd hJen hCE hXi
    change μ[X j | ℱ i] ω ≤ X i ω at hOrd
    change φ (μ[X j | ℱ i] ω) ≤ μ[Y j | ℱ i] ω at hJen
    change 0 ≤ μ[X j | ℱ i] ω at hCE
    have hReverse := hφanti (Set.mem_Ici.mpr hCE) (Set.mem_Ici.mpr hXi) hOrd
    exact hReverse.trans hJen
  exact ⟨hYsub, fun n => ⟨(hYrange n).mono fun ω h => h.1,
    (hYrange n).mono fun ω h => h.2⟩⟩

end ProSto.Martingales
