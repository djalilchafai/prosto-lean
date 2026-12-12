import Mathlib
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Rational-time events for the Brownian small-time supremum

Source: `ch-brownien.tex`, proof of `bmprop` (ii), lines 655–663. A continuous
path has positive supremum on `[0,t]` exactly when it is positive at a
rational time in that interval. This module proves that deterministic
identification, then uses the almost-sure continuity from `IsBrownianReal` to
obtain an AE event equality. The countable rational event is measurable in an
adapted filtration. The AE equality does not imply measurability of the raw
supremum event without completeness, and `IsBrownianReal` supplies no
filtration, so adaptation remains explicit. The intersection, probability
limit, lower bound and zero–one-law steps of the source proof remain separate.
-/

open MeasureTheory ProbabilityTheory
open Filter
open scoped Topology
open scoped NNReal

namespace ProSto.Brownian

/-- A path is positive at some nonnegative rational time not exceeding `t`. -/
noncomputable def rationalPositiveTimeEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) : Set Ω :=
  ⋃ q : ℚ, if 0 ≤ q ∧ Real.toNNReal q ≤ t
    then {ω | 0 < B (Real.toNNReal q) ω} else ∅

/-- Membership in the countable union is exactly the existence of a positive
    rational time in the interval. -/
theorem mem_rationalPositiveTimeEvent_iff
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω) :
    ω ∈ rationalPositiveTimeEvent (B := B) t ↔
      ∃ q : ℚ, 0 ≤ q ∧ Real.toNNReal q ≤ t ∧ 0 < B (Real.toNNReal q) ω := by
  simp [rationalPositiveTimeEvent, and_assoc]

/-- The ordinary path supremum on the compact time interval `[0,t]`. -/
noncomputable def pathSupremum
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun s : ℝ≥0 ↦ B s ω) '' Set.Icc (0 : ℝ≥0) t)

/-- The actual positive-supremum event used in the course. -/
def positivePathSupremumEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) : Set Ω :=
  {ω | 0 < pathSupremum (B := B) t ω}

/-- On a continuous path, a strictly positive supremum on a compact interval
    is attained at a strictly positive path value. -/
theorem pathSupremum_pos_iff_exists_positive_time
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ht : 0 < t) (ω : Ω)
    (hcont : Continuous (B · ω)) :
    0 < pathSupremum (B := B) t ω ↔
      ∃ s ∈ Set.Icc (0 : ℝ≥0) t, 0 < B s ω := by
  let f : ℝ≥0 → ℝ := fun s ↦ B s ω
  obtain ⟨sMax, hMaxMem, hmax⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) t)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_of_lt ht)) hcont.continuousOn
  have hnonempty : (f '' Set.Icc (0 : ℝ≥0) t).Nonempty :=
    ⟨f 0, ⟨0, ⟨le_rfl, le_of_lt ht⟩, rfl⟩⟩
  have hbounded : BddAbove (f '' Set.Icc (0 : ℝ≥0) t) := by
    refine ⟨f sMax, ?_⟩
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hmax hu
  constructor
  · intro hsup
    have hle : sSup (f '' Set.Icc (0 : ℝ≥0) t) ≤ f sMax := by
      apply csSup_le hnonempty
      intro y hy
      rcases hy with ⟨u, hu, rfl⟩
      exact hmax hu
    have hsup' : 0 < sSup (f '' Set.Icc (0 : ℝ≥0) t) := by
      simpa [pathSupremum, f] using hsup
    have hspos : 0 < f sMax := lt_of_lt_of_le hsup' hle
    exact ⟨sMax, hMaxMem, hspos⟩
  · rintro ⟨s, hs, hspos⟩
    have hle : f s ≤ sSup (f '' Set.Icc (0 : ℝ≥0) t) :=
      le_csSup hbounded ⟨s, hs, rfl⟩
    exact lt_of_lt_of_le hspos (by simpa [pathSupremum, f] using hle)

/-- Continuity turns any positive value on `[0,t]` into a positive value at a
    rational time in the same interval. The endpoint cases use rationals from
    the interior of the interval, which is nonempty because `t > 0`. -/
theorem exists_rational_positive_time_of_continuous
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ht : 0 < t) (ω : Ω)
    (hcont : Continuous (B · ω))
    {s : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ≥0) t) (hspos : 0 < B s ω) :
    ∃ q : ℚ, 0 ≤ q ∧ Real.toNNReal q ≤ t ∧ 0 < B (Real.toNNReal q) ω := by
  let f : ℝ≥0 → ℝ := fun u ↦ B u ω
  have hpositiveNhd : {u | 0 < f u} ∈ 𝓝 s :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hspos))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpositiveNhd
  let δ : ℝ≥0 := Real.toNNReal ε
  have hδpos : 0 < δ := Real.toNNReal_pos.mpr hε
  have hδcoe : (δ : ℝ) = ε := Real.coe_toNNReal ε (le_of_lt hε)
  by_cases hst : s < t
  · have hu : s < min t (s + δ) := lt_min hst (lt_add_of_pos_right s hδpos)
    obtain ⟨q, hq0, hqs, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn s (min t (s + δ))).mp hu
    have hqtime : Real.toNNReal q ≤ t := le_of_lt (lt_of_lt_of_le hqu (min_le_left _ _))
    have hdist : dist (Real.toNNReal q) s < ε := by
      rw [NNReal.dist_eq, abs_of_nonneg]
      · have hqr : (Real.toNNReal q : ℝ) < (s : ℝ) + ε := by
          have hqcoer : (Real.toNNReal q : ℝ) = q :=
            Real.coe_toNNReal q (Rat.cast_nonneg.mpr hq0)
          have hqbound : Real.toNNReal q < s + δ :=
            lt_of_lt_of_le hqu (min_le_right _ _)
          have hqboundR : (Real.toNNReal q : ℝ) < (s : ℝ) + (δ : ℝ) := by
            exact_mod_cast hqbound
          rw [hδcoe] at hqboundR
          exact hqboundR
        linarith
      · have hqsR : (s : ℝ) < (Real.toNNReal q : ℝ) := by exact_mod_cast hqs
        linarith
    have hqpos : 0 < f (Real.toNNReal q) := hball hdist
    exact ⟨q, hq0, hqtime, hqpos⟩
  · have hstEq : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    have hspos' : 0 < s := by rw [hstEq]; exact ht
    let δ' : ℝ≥0 := min δ (s / 2)
    have hδ'pos : 0 < δ' := lt_min hδpos (half_pos hspos')
    have hδ'le : δ' ≤ s := le_trans (min_le_right _ _) (by linarith)
    have hlow : s - δ' < s := tsub_lt_self hspos' hδ'pos
    obtain ⟨q, hq0, hqlow, hqs⟩ := (NNReal.lt_iff_exists_rat_btwn (s - δ') s).mp hlow
    have hqtime : Real.toNNReal q ≤ t := by rw [← hstEq]; exact le_of_lt hqs
    have hdist : dist (Real.toNNReal q) s < ε := by
      rw [NNReal.dist_eq]
      have hqle : Real.toNNReal q ≤ s := le_of_lt hqs
      rw [abs_of_nonpos]
      · exact_mod_cast (by
          have hqbound : s < δ' + Real.toNNReal q :=
            (tsub_lt_iff_left hδ'le).mp hqlow
          have hreal : (s : ℝ) < (δ' : ℝ) + (Real.toNNReal q : ℝ) := by exact_mod_cast hqbound
          have hδ'lt : (δ' : ℝ) ≤ ε := by
            have hle : δ' ≤ δ := min_le_left δ (s / 2)
            have hleR : (δ' : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hle
            rw [hδcoe] at hleR
            exact hleR
          linarith)
      · have hqleR : (Real.toNNReal q : ℝ) ≤ (s : ℝ) := by exact_mod_cast hqle
        exact sub_nonpos.mpr hqleR
    have hqpos : 0 < f (Real.toNNReal q) := hball hdist
    exact ⟨q, hq0, hqtime, hqpos⟩

/-- On a continuous path, positivity of the compact-interval supremum is
    equivalent to positivity at some rational time in the interval. -/
theorem pathSupremum_pos_iff_rational_time
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ht : 0 < t) (ω : Ω)
    (hcont : Continuous (B · ω)) :
    0 < pathSupremum (B := B) t ω ↔
      ∃ q : ℚ, 0 ≤ q ∧ Real.toNNReal q ≤ t ∧ 0 < B (Real.toNNReal q) ω := by
  rw [pathSupremum_pos_iff_exists_positive_time t ht ω hcont]
  constructor
  · rintro ⟨s, hs, hspos⟩
    exact exists_rational_positive_time_of_continuous t ht ω hcont hs hspos
  · rintro ⟨q, hq0, hqt, hqpos⟩
    exact ⟨Real.toNNReal q, ⟨(Real.toNNReal q).property, hqt⟩, hqpos⟩

/-- For a continuous path, the course's positive-supremum event agrees exactly
    with its countable rational-time description. -/
theorem positivePathSupremumEvent_iff_rational
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ht : 0 < t) (ω : Ω)
    (hcont : Continuous (B · ω)) :
    ω ∈ positivePathSupremumEvent (B := B) t ↔
      ω ∈ rationalPositiveTimeEvent (B := B) t := by
  change 0 < pathSupremum (B := B) t ω ↔
    ω ∈ rationalPositiveTimeEvent (B := B) t
  rw [pathSupremum_pos_iff_rational_time t ht ω hcont]
  exact (mem_rationalPositiveTimeEvent_iff t ω).symm

/-- `IsBrownianReal` provides continuity almost surely, hence the actual
    supremum event and its rational-time version agree almost surely. This is
    only an AE equality: without completeness it does not by itself establish
    measurability of the original supremum event. -/
theorem ae_positivePathSupremumEvent_iff_rational
    {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (brownian : IsBrownianReal B P) (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P,
      ω ∈ positivePathSupremumEvent (B := B) t ↔
        ω ∈ rationalPositiveTimeEvent (B := B) t := by
  filter_upwards [brownian.cont] with ω hcont
  exact positivePathSupremumEvent_iff_rational t ht ω hcont

/-- The rational-time version of the positive supremum event is measurable
    in `F t` when the process is adapted to `F`. -/
theorem measurable_rationalPositiveTimeEvent
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} (F : MeasureTheory.Filtration ℝ≥0 mΩ) (t : ℝ≥0)
    (hadapt : ∀ s, Measurable[F s] (B s)) :
    MeasurableSet[F t] (rationalPositiveTimeEvent (B := B) t) := by
  change MeasurableSet[F t]
    (⋃ q : ℚ, if 0 ≤ q ∧ Real.toNNReal q ≤ t
      then {ω | 0 < B (Real.toNNReal q) ω} else ∅)
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : 0 ≤ q ∧ Real.toNNReal q ≤ t
  · rw [ite_eq_left hq]
    exact (measurableSet_Ioi (a := (0 : ℝ))).preimage
      ((hadapt (Real.toNNReal q)).mono (F.mono hq.2) le_rfl)
  · rw [ite_eq_right hq]
    simp

/-- Since `F t` is a sub-sigma-algebra of the ambient one, the rational-time
    event is also measurable in the underlying space. -/
theorem measurable_rationalPositiveTimeEvent_ambient
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} (F : MeasureTheory.Filtration ℝ≥0 mΩ) (t : ℝ≥0)
    (hadapt : ∀ s, Measurable[F s] (B s)) :
    @MeasurableSet Ω mΩ (rationalPositiveTimeEvent (B := B) t) := by
  exact F.le t _ (measurable_rationalPositiveTimeEvent F t hadapt)

/-- Adaptedness puts every rational-time positive event before time `t` in
    the sigma-algebra `F t`. -/
theorem rationalPositiveTimeEvent_mem_filtration
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} (F : MeasureTheory.Filtration ℝ≥0 mΩ) (t : ℝ≥0)
    (hadapt : ∀ s, Measurable[F s] (B s)) :
    MeasurableSet[F t] (rationalPositiveTimeEvent (B := B) t) :=
  measurable_rationalPositiveTimeEvent F t hadapt

end ProSto.Brownian
