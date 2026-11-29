import ProSto.Brownian.BmpropSmallTimeSupAssembly

/-!
# The small-time negative-infimum half of the Brownian path argument

Source: `ch-brownien.tex`, proof of `bmprop` (ii), lines 665–666. The course
obtains the infimum statement by applying the positive-supremum result to
`-B`. This module uses Mathlib's `IsBrownianReal.neg`, preserves explicit
filtration adaptation, and identifies `sup(-B)>0` with `inf(B)<0` by the exact
order identity `sSup (-S) = -sInf S`. No completeness assumption is used.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The path infimum on the compact time interval `[0,t]`. -/
noncomputable def pathInfimum
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω) : ℝ :=
  sInf ((fun s : ℝ≥0 ↦ B s ω) '' Set.Icc (0 : ℝ≥0) t)

/-- The raw event that the path infimum on `[0,t]` is strictly negative. -/
def negativePathInfimumEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) : Set Ω :=
  {ω | pathInfimum (B := B) t ω < 0}

/-- Negation converts the interval supremum exactly into the negative of its
    interval infimum. -/
theorem pathSupremum_neg_eq_neg_pathInfimum
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω) :
    pathSupremum (B := fun s ω ↦ -B s ω) t ω = -pathInfimum (B := B) t ω := by
  unfold pathSupremum pathInfimum
  have himage : (fun s : ℝ≥0 ↦ -B s ω) '' Set.Icc (0 : ℝ≥0) t =
      (fun x : ℝ ↦ -x) '' ((fun s : ℝ≥0 ↦ B s ω) '' Set.Icc 0 t) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨B x ω, ⟨x, hx, rfl⟩, hxy⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, hzy⟩
      exact ⟨x, hx, hzy⟩
  rw [himage, Set.image_neg_eq_neg, Real.sSup_neg]

/-- On every path, the positive-supremum event for `-B` is exactly the
    negative-infimum event for `B`. -/
theorem positiveNegSupremum_iff_negativeInfimum
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω) :
    ω ∈ positivePathSupremumEvent (B := fun s ω ↦ -B s ω) t ↔
      ω ∈ negativePathInfimumEvent (B := B) t := by
  change 0 < pathSupremum (B := fun s ω ↦ -B s ω) t ω ↔
    pathInfimum (B := B) t ω < 0
  rw [pathSupremum_neg_eq_neg_pathInfimum]
  exact neg_pos

/-- The raw supremum and infimum intersections are equal as events, by the
    pathwise order identity. -/
theorem bmpropNegSupIntersection_eq_infIntersection
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} :
    (⋂ n, bmpropRawSupremumEvent (B := fun s ω ↦ -B s ω) n) =
      (⋂ n, negativePathInfimumEvent (B := B) (bmpropTime n)) := by
  ext ω
  simp only [Set.mem_iInter]
  constructor
  · intro h n
    exact (positiveNegSupremum_iff_negativeInfimum (bmpropTime n) ω).mp (h n)
  · intro h n
    exact (positiveNegSupremum_iff_negativeInfimum (bmpropTime n) ω).mpr (h n)

/-- Applying the source's positive-supremum assembly to `-B` proves the
    corresponding small-time infimum conclusion. The ambient filtration,
    adaptation, and Blumenthal zero-one law remain explicit assumptions. -/
theorem probability_bmpropRawInfimumIntersection_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (brownian : IsBrownianReal B P)
    (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ s, Measurable[F s] (B s))
    (hZeroOne : ∀ E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plusAll F] E → P E = 0 ∨ P E = 1) :
    P (⋂ n, negativePathInfimumEvent (B := B) (bmpropTime n)) = 1 := by
  have hNegAdapt : ∀ s, Measurable[F s] (fun ω ↦ -B s ω) := by
    intro s
    exact measurable_neg.comp (hadapt s)
  have hNegProb : P (⋂ n, bmpropRawSupremumEvent
      (B := fun s ω ↦ -B s ω) n) = 1 :=
    probability_bmpropRawIntersection_eq_one P brownian.neg F hNegAdapt hZeroOne
  rw [← bmpropNegSupIntersection_eq_infIntersection]
  exact hNegProb

end ProSto.Brownian
