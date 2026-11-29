import ProSto.Brownian.BmpropUnboundedPathsNaturalZeroOne
import ProSto.Brownian.BmpropNoMonotoneIntervalAlmostSure
import ProSto.Brownian.BmpropUnboundedLevelHits

/-! Source `ch-brownien.tex`, theorem `bmprop`: instantiate the natural
filtrations in the printed Blumenthal/oscillation/scaling/IVT argument.
Coordinate measurability is part of the printed Brownian definition. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

lemma bmprop_natural_adapted {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    Measurable[Filtration.natural B (fun t => (hm t).stronglyMeasurable) t] (B t) := by
  apply Measurable.mono (comap_measurable (B t)) ?_ le_rfl
  exact le_iSup_of_le t (le_iSup_of_le (show t ≤ t from le_rfl) le_rfl)

lemma bmprop_natural_zero_one_all {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (A : Set Ω) (hA : MeasurableSet[bmpropF0plusAll
      (Filtration.natural B (fun t => (hm t).stronglyMeasurable))] A) :
    P A = 0 ∨ P A = 1 := by
  apply bmprop_natural_F0plus_zero_one hB hm A
  rwa [bmpropF0plus_eq_all]

/-- The source's right oscillation assertion, with every filtration and
zero-one input derived from the Brownian process. -/
theorem bmprop_right_oscillations_natural {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (q : ℝ≥0) :
    ∀ᵐ ω ∂P, ω ∈ rightOscillationEvent (B := B) q := by
  let C : ℝ≥0 → Ω → ℝ := fun t ω => B (q + t) ω - B q ω
  have hC : IsBrownianReal C P := hB.shift q
  have hmC : ∀ t, Measurable (C t) := fun t => (hm (q + t)).sub (hm q)
  exact ae_rightOscillation_at P hB q
    (Filtration.natural C (fun t => (hmC t).stronglyMeasurable))
    (bmprop_natural_adapted C hmC)
    (fun A _ hA => bmprop_natural_zero_one_all hC hmC A hA)

/-- The source's no-monotone-interval assertion with its rational-shift
filtrations instantiated, rather than assumed. -/
theorem bmprop_no_monotone_interval_natural {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b →
      ¬ MonotoneOn (fun t => B t ω) (Set.Icc a b) ∧
      ¬ AntitoneOn (fun t => B t ω) (Set.Icc a b) := by
  let C (q : NonnegativeRationalTime) : ℝ≥0 → Ω → ℝ :=
    fun t ω => B (Real.toNNReal (q.1 : ℝ) + t) ω - B (Real.toNNReal (q.1 : ℝ)) ω
  have hmC : ∀ q t, Measurable (C q t) := fun q t =>
    (hm _).sub (hm _)
  exact ae_no_monotoneOn_nontrivial_closed_interval P hB
    (fun q => Filtration.natural (C q) (fun t => (hmC q t).stronglyMeasurable))
    (fun q => bmprop_natural_adapted (C q) (hmC q))
    (fun q A _ hA => bmprop_natural_zero_one_all (hB.shift _) (hmC q) A hA)

/-- Positive unit supremum needed for the source scaling argument. -/
lemma bmprop_unit_sup_positive_natural {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    P (positivePathSupremumEvent (B := B) 1) = 1 := by
  have hae : ∀ᵐ ω ∂P, ω ∈ positivePathSupremumEvent (B := B) 1 := by
    filter_upwards [bmprop_right_oscillations_natural hB hm 0,
      hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hosc hz
    have hh := (hosc 1 (by norm_num)).2
    simpa [positivePathSupremumEvent, pathSupremum, hz] using hh
  have he : positivePathSupremumEvent (B := B) 1 =ᵐ[P] Set.univ := by
    filter_upwards [hae] with ω hω
    simp [hω]
  rw [measure_congr he, measure_univ]

/-- All path conclusions (ii)--(v) of `bmprop` on one full-measure set;
(i) is `bmprop_natural_F0plus_zero_one`. Hitting every level is simultaneous
in the level, as printed, rather than a separate null set for each level. -/
theorem bmprop_full_source_paths {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P,
      (∀ ε : ℝ≥0, 0 < ε → pathInfimum (B := B) ε ω < 0 ∧
        0 < pathSupremum (B := B) ε ω) ∧
      (bmpropGlobalSupremum (B := B) ω = ⊤ ∧
       bmpropGlobalInfimum (B := B) ω = ⊥ ∧
       Filter.limsup (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop = ⊤ ∧
       Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop = ⊥) ∧
      (∀ a : ℝ, ¬ BddAbove (levelHitTimes (fun t => B t ω) a)) ∧
      (∀ a b : ℝ≥0, a < b →
        ¬ MonotoneOn (fun t => B t ω) (Set.Icc a b) ∧
        ¬ AntitoneOn (fun t => B t ω) (Set.Icc a b)) := by
  have hp := bmprop_unit_sup_positive_natural hB hm
  have hn := bmprop_unit_sup_positive_natural hB.neg (fun t => (hm t).neg)
  filter_upwards [bmprop_right_oscillations_natural hB hm 0,
    hB.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    bmprop_unboundedPaths_natural hB hm,
    bmprop_tailExcursions_ae hB hm hp hn,
    hB.cont, bmprop_no_monotone_interval_natural hB hm]
    with ω hosc hz hunb hexc hcont hmono
  refine ⟨?_, ⟨hunb.1, hunb.2.1, hunb.2.2.1.symm.trans hunb.1,
    hunb.2.2.2.symm.trans hunb.2.1⟩, ?_, hmono⟩
  · intro ε hε
    simpa [pathInfimum, pathSupremum, hz] using hosc ε hε
  · intro a
    apply levelHitTimes_not_bddAbove _ hcont
    · intro b R
      obtain ⟨t, ht, hb⟩ := (hexc R (-b)).2
      exact ⟨t, ht, by simpa using hb⟩
    · intro b R
      exact (hexc R b).1
end ProSto.Brownian
