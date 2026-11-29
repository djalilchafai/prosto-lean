import ProSto.Brownian.ScalingComplete
import ProSto.Brownian.BmpropSmallTimeSupAssembly
import ProSto.Brownian.BmpropBlumenthalZeroOneAEModification

/-!
# Unbounded Brownian paths: scaling and the source's level events

Source: `ch-brownien.tex`, proof of `bmprop` (iii), lines 656–685. The proof
starts from the positive small-time result (ii), applies space-time scaling,
uses continuity from below, then intersects over integer levels and transfers
to limsup/liminf by continuity. This module first records the exact bridge
needed to use `spacetimeinv` on measurable rational-time path events: two
Brownian processes have the same law on the full product path space, since
their finite-dimensional laws are the common `projectiveFamily`.

The source's compact and infinite suprema are not assumed measurable. The
formalization will use their rational-time representatives and AE continuity
identifications, retaining the filtration/adaptation and zero-one inputs
required by item (ii).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- Brownian processes with measurable evaluations induce the same measure on
the product path space. This is the law-invariance bridge used after
`space_time_scaled_brownian`; it follows from the shared finite-dimensional
projective family, not from an event-specific scaling assumption. -/
theorem brownian_pathMap_law_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B C : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (hBmeas : ∀ t, Measurable (B t)) (hCmeas : ∀ t, Measurable (C t)) :
    Measure.map (fun ω t => B t ω) P = Measure.map (fun ω t => C t ω) P := by
  let pathB : Ω → ℝ≥0 → ℝ := fun ω t => B t ω
  let pathC : Ω → ℝ≥0 → ℝ := fun ω t => C t ω
  have hPathB : Measurable pathB := measurable_pi_iff.mpr hBmeas
  have hPathC : Measurable pathC := measurable_pi_iff.mpr hCmeas
  have hProjectiveB : IsProjectiveLimit (Measure.map pathB P)
      ProbabilityTheory.BrownianReal.projectiveFamily := by
    intro I
    have hRestrict : Measurable (fun x : (ℝ≥0 → ℝ) => I.restrict x) := by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_pi_apply (i : ℝ≥0)
    rw [Measure.map_map hRestrict hPathB]
    exact (hB.toIsPreBrownianReal.hasLaw I).map_eq
  have hProjectiveC : IsProjectiveLimit (Measure.map pathC P)
      ProbabilityTheory.BrownianReal.projectiveFamily := by
    intro I
    have hRestrict : Measurable (fun x : (ℝ≥0 → ℝ) => I.restrict x) := by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_pi_apply (i : ℝ≥0)
    rw [Measure.map_map hRestrict hPathC]
    exact (hC.toIsPreBrownianReal.hasLaw I).map_eq
  exact hProjectiveB.unique hProjectiveC

/-- Compact continuity turns a strict supremum inequality into an actual
time at which the path exceeds the level. -/
theorem pathSupremum_gt_iff_exists_time
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ht : 0 < t)
    (a : ℝ) (ω : Ω) (hcont : Continuous (B · ω)) :
    a < pathSupremum (B := B) t ω ↔
      ∃ s ∈ Set.Icc (0 : ℝ≥0) t, a < B s ω := by
  let f : ℝ≥0 → ℝ := fun s => B s ω
  obtain ⟨sMax, hMaxMem, hmax⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) t)).exists_isMaxOn
      (Set.nonempty_Icc.mpr ht.le) hcont.continuousOn
  have hnonempty : (f '' Set.Icc (0 : ℝ≥0) t).Nonempty :=
    ⟨f 0, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩
  have hbounded : BddAbove (f '' Set.Icc (0 : ℝ≥0) t) := by
    refine ⟨f sMax, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact hmax hs
  constructor
  · intro hsup
    have hle : pathSupremum (B := B) t ω ≤ f sMax := by
      unfold pathSupremum
      apply csSup_le hnonempty
      rintro y ⟨s, hs, rfl⟩
      exact hmax hs
    exact ⟨sMax, hMaxMem, lt_of_lt_of_le hsup (by simpa [f] using hle)⟩
  · rintro ⟨s, hs, hslevel⟩
    have hle : f s ≤ sSup (f '' Set.Icc (0 : ℝ≥0) t) :=
      le_csSup hbounded ⟨s, hs, rfl⟩
    exact lt_of_lt_of_le hslevel (by simpa [pathSupremum, f] using hle)

/-- A rational-time representative of the event that the path exceeds a level
somewhere on `[0,t]`. -/
def bmpropRationalSupLevelEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (a : ℝ) : Set Ω :=
  ⋃ q : ℚ, if 0 ≤ q ∧ Real.toNNReal q ≤ t
    then {ω | a < B (Real.toNNReal q) ω} else ∅

theorem mem_bmpropRationalSupLevelEvent_iff
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (a : ℝ) (ω : Ω) :
    ω ∈ bmpropRationalSupLevelEvent (B := B) t a ↔
      ∃ q : ℚ, 0 ≤ q ∧ Real.toNNReal q ≤ t ∧ a < B (Real.toNNReal q) ω := by
  simp [bmpropRationalSupLevelEvent, and_assoc]

theorem bmpropRationalSupLevelEvent_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ t, Measurable[mΩ] (B t)) (t : ℝ≥0) (a : ℝ) :
    @MeasurableSet Ω mΩ (bmpropRationalSupLevelEvent (B := B) t a) := by
  unfold bmpropRationalSupLevelEvent
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : 0 ≤ q ∧ Real.toNNReal q ≤ t
  · rw [ite_eq_left hq]
    exact measurableSet_Ioi.preimage (hadapt (Real.toNNReal q))
  · rw [ite_eq_right hq]
    simp

/-- The same rational-time level event on product path space. -/
def bmpropPathSupLevelSet (t : ℝ≥0) (a : ℝ) : Set (ℝ≥0 → ℝ) :=
  ⋃ q : ℚ, if 0 ≤ q ∧ Real.toNNReal q ≤ t
    then {x | a < x (Real.toNNReal q)} else ∅

theorem bmpropPathSupLevelSet_measurable (t : ℝ≥0) (a : ℝ) :
    MeasurableSet (bmpropPathSupLevelSet t a) := by
  unfold bmpropPathSupLevelSet
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : 0 ≤ q ∧ Real.toNNReal q ≤ t
  · rw [ite_eq_left hq]
    exact measurableSet_Ioi.preimage (measurable_pi_apply (Real.toNNReal q))
  · rw [ite_eq_right hq]
    simp

theorem bmpropRationalSupLevelEvent_eq_pathMap_preimage
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (a : ℝ) :
    bmpropRationalSupLevelEvent (B := B) t a =
      (fun ω s => B s ω) ⁻¹' bmpropPathSupLevelSet t a := by
  ext ω
  simp [bmpropRationalSupLevelEvent, bmpropPathSupLevelSet]

private theorem pathSupremum_gt_iff_rational_aux
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ht : 0 < t)
    (a : ℝ) (ω : Ω) (hcont : Continuous (B · ω)) :
    a < pathSupremum (B := B) t ω ↔
      ω ∈ bmpropRationalSupLevelEvent (B := B) t a := by
  constructor
  · intro hsup
    obtain ⟨s, hs, hslevel⟩ :=
      (pathSupremum_gt_iff_exists_time t ht a ω hcont).1 hsup
    let shifted : ℝ≥0 → Ω → ℝ := fun u _ => B u ω - a
    have hshifted : Continuous (shifted · ω) := by
      change Continuous (fun u : ℝ≥0 => B u ω - a)
      exact hcont.sub continuous_const
    have hpos : 0 < shifted s ω := by dsimp [shifted]; linarith
    obtain ⟨q, hq0, hqt, hqpos⟩ :=
      exists_rational_positive_time_of_continuous t ht ω hshifted hs hpos
    apply (mem_bmpropRationalSupLevelEvent_iff t a ω).2
    refine ⟨q, hq0, hqt, ?_⟩
    dsimp [shifted] at hqpos
    linarith
  · intro h
    obtain ⟨q, hq0, hqt, hlevel⟩ :=
      (mem_bmpropRationalSupLevelEvent_iff t a ω).1 h
    exact (pathSupremum_gt_iff_exists_time t ht a ω hcont).2
      ⟨Real.toNNReal q, ⟨(Real.toNNReal q).property, hqt⟩, hlevel⟩

/-- The compact-interval probability identity in the source, obtained by
space-time scaling and uniqueness of the Brownian path law. -/
theorem bmprop_compactSup_scaling_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (ε : ℝ≥0) (hε : 0 < ε) :
    P {ω | (ε : ℝ) < pathSupremum (B := B) 1 ω} =
      P {ω | 1 < pathSupremum (B := B) (ε ^ 2)⁻¹ ω} := by
  let c : ℝ≥0 := ε ^ 2
  let T : ℝ≥0 := c⁻¹
  let C : ℝ≥0 → Ω → ℝ := fun t ω => (Real.sqrt (c : ℝ))⁻¹ * B (c * t) ω
  have hcpos : 0 < c := pow_pos hε 2
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hcT : c * T = 1 := by simp [T, hcne]
  have hsqrt : Real.sqrt (c : ℝ) = (ε : ℝ) := by
    rw [show (c : ℝ) = (ε : ℝ) ^ 2 by simp [c],
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by exact_mod_cast hε.le)]
  have hC : IsBrownianReal C P := by
    simpa [C, c] using space_time_scaled_brownian brownian c hcne
  have hCmeas : ∀ t, Measurable (C t) := by
    intro t
    exact measurable_const.mul (hadapt (c * t))
  have hPathB : Measurable (fun ω t => B t ω) := measurable_pi_iff.mpr hadapt
  have hPathC : Measurable (fun ω t => C t ω) := measurable_pi_iff.mpr hCmeas
  have hPathLaw := brownian_pathMap_law_eq brownian hC hadapt hCmeas
  have hPathwise : ∀ᵐ ω ∂P,
      ((ε : ℝ) < pathSupremum (B := B) 1 ω) ↔
        (1 < pathSupremum (B := C) T ω) := by
    filter_upwards [brownian.cont, hC.cont] with ω hBcont hCcont
    rw [pathSupremum_gt_iff_exists_time 1 (by norm_num) (ε : ℝ) ω hBcont]
    rw [pathSupremum_gt_iff_exists_time T (by
      have hTpos : 0 < T := inv_pos.mpr hcpos
      simpa [T] using hTpos) 1 ω hCcont]
    constructor
    · rintro ⟨s, hs, hlevel⟩
      let t : ℝ≥0 := T * s
      have ht : t ∈ Set.Icc (0 : ℝ≥0) T := by
        constructor
        · positivity
        · dsimp [t]
          calc
            T * s ≤ T * 1 := mul_le_mul_of_nonneg_left hs.2 T.2
            _ = T := by simp
      refine ⟨t, ht, ?_⟩
      have htime : c * t = s := by
        dsimp [t, T]
        calc
          c * (c⁻¹ * s) = (c * c⁻¹) * s := by ring
          _ = s := by rw [mul_inv_cancel₀ hcne, one_mul]
      have hscaled : 1 < (Real.sqrt (c : ℝ))⁻¹ * B (c * t) ω := by
        rw [htime, hsqrt]
        have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
        have hmul : 1 * (ε : ℝ) < B s ω := by simpa using hlevel
        have hdiv : 1 < B s ω / (ε : ℝ) := by
          exact (lt_div_iff₀ hεR).2 hmul
        simpa [div_eq_mul_inv, mul_comm] using hdiv
      simpa [C] using hscaled
    · rintro ⟨t, ht, hlevel⟩
      let s : ℝ≥0 := c * t
      have hs : s ∈ Set.Icc (0 : ℝ≥0) 1 := by
        constructor
        · positivity
        · dsimp [s]
          calc
            c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2 c.2
            _ = 1 := hcT
      have htime : c * t = s := rfl
      have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
      have hscaled : 1 < B (c * t) ω / (ε : ℝ) := by
        have hscaled' : 1 < (Real.sqrt (c : ℝ))⁻¹ * B (c * t) ω := by
          simpa [C] using hlevel
        simpa [hsqrt, div_eq_mul_inv, mul_comm] using hscaled'
      have hlevelB' : (ε : ℝ) < B (c * t) ω := by
        simpa using (lt_div_iff₀ hεR).1 hscaled
      have hlevelB : (ε : ℝ) < B s ω := by simpa [htime] using hlevelB'
      exact ⟨s, hs, by simpa [htime] using hlevelB⟩
  have hRawEq : {ω | (ε : ℝ) < pathSupremum (B := B) 1 ω} =ᵐ[P]
      {ω | 1 < pathSupremum (B := C) T ω} := by
    filter_upwards [hPathwise] with ω hω
    exact propext hω
  have hRawRatB : {ω | (ε : ℝ) < pathSupremum (B := B) 1 ω} =ᵐ[P]
      bmpropRationalSupLevelEvent (B := B) 1 (ε : ℝ) := by
    filter_upwards [brownian.cont] with ω hω
    exact propext (pathSupremum_gt_iff_rational_aux 1 (by norm_num) (ε : ℝ) ω hω)
  have hRawRatC : {ω | 1 < pathSupremum (B := C) T ω} =ᵐ[P]
      bmpropRationalSupLevelEvent (B := C) T 1 := by
    filter_upwards [hC.cont] with ω hω
    exact propext (pathSupremum_gt_iff_rational_aux T (inv_pos.mpr hcpos) 1 ω hω)
  have hRawRatBT : {ω | 1 < pathSupremum (B := B) T ω} =ᵐ[P]
      bmpropRationalSupLevelEvent (B := B) T 1 := by
    filter_upwards [brownian.cont] with ω hω
    exact propext (pathSupremum_gt_iff_rational_aux T (inv_pos.mpr hcpos) 1 ω hω)
  let E := bmpropPathSupLevelSet T 1
  have hE : MeasurableSet E := bmpropPathSupLevelSet_measurable T 1
  have hRatLaw : P (bmpropRationalSupLevelEvent (B := C) T 1) =
      P (bmpropRationalSupLevelEvent (B := B) T 1) := by
    rw [bmpropRationalSupLevelEvent_eq_pathMap_preimage,
      bmpropRationalSupLevelEvent_eq_pathMap_preimage]
    rw [← Measure.map_apply hPathC hE, ← hPathLaw, Measure.map_apply hPathB hE]
  calc
    P {ω | (ε : ℝ) < pathSupremum (B := B) 1 ω} =
        P {ω | 1 < pathSupremum (B := C) T ω} := by
          rw [← MeasureTheory.measure_congr hRawEq]
    _ = P (bmpropRationalSupLevelEvent (B := C) T 1) :=
          MeasureTheory.measure_congr hRawRatC
    _ = P (bmpropRationalSupLevelEvent (B := B) T 1) := hRatLaw
    _ = P {ω | 1 < pathSupremum (B := B) T ω} :=
          (MeasureTheory.measure_congr hRawRatBT).symm

/-- On a continuous path, exceeding a level on a nondegenerate compact
interval is equivalent to exceeding it at a rational time there. -/
theorem pathSupremum_gt_iff_rational
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ht : 0 < t)
    (a : ℝ) (ω : Ω) (hcont : Continuous (B · ω)) :
    a < pathSupremum (B := B) t ω ↔
      ω ∈ bmpropRationalSupLevelEvent (B := B) t a := by
  let f : ℝ≥0 → ℝ := fun s => B s ω
  obtain ⟨sMax, hMaxMem, hmax⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) t)).exists_isMaxOn
      (Set.nonempty_Icc.mpr ht.le) hcont.continuousOn
  have hnonempty : (f '' Set.Icc (0 : ℝ≥0) t).Nonempty :=
    ⟨f 0, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩
  have hbounded : BddAbove (f '' Set.Icc (0 : ℝ≥0) t) := by
    refine ⟨f sMax, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact hmax hs
  constructor
  · intro hsup
    have hle : pathSupremum (B := B) t ω ≤ f sMax := by
      unfold pathSupremum
      apply csSup_le hnonempty
      rintro y ⟨s, hs, rfl⟩
      exact hmax hs
    have hsMax : a < B sMax ω := by
      dsimp [f] at hle
      exact lt_of_lt_of_le hsup hle
    let shifted : ℝ≥0 → Ω → ℝ := fun s _ => B s ω - a
    have hshifted : Continuous (shifted · ω) := by
      change Continuous (fun s : ℝ≥0 => B s ω - a)
      exact hcont.sub continuous_const
    have hshiftpos : 0 < shifted sMax ω := by
      dsimp [shifted]
      linarith
    obtain ⟨q, hq0, hqt, hqpos⟩ :=
      exists_rational_positive_time_of_continuous t ht ω hshifted
        hMaxMem hshiftpos
    have hqlevel : a < B (Real.toNNReal q) ω := by
      dsimp [shifted] at hqpos
      linarith
    change ω ∈ ⋃ q : ℚ, if 0 ≤ q ∧ Real.toNNReal q ≤ t
      then {ω | a < B (Real.toNNReal q) ω} else ∅
    rw [Set.mem_iUnion]
    exact ⟨q, by simp [hq0, hqt, hqlevel]⟩
  · intro hq
    change ω ∈ ⋃ q : ℚ, if 0 ≤ q ∧ Real.toNNReal q ≤ t
      then {ω | a < B (Real.toNNReal q) ω} else ∅ at hq
    rw [Set.mem_iUnion] at hq
    obtain ⟨q, hq⟩ := hq
    by_cases htime : 0 ≤ q ∧ Real.toNNReal q ≤ t
    · have hqtime : Real.toNNReal q ∈ Set.Icc (0 : ℝ≥0) t :=
        ⟨(Real.toNNReal q).property, htime.2⟩
      have hqlevel : a < B (Real.toNNReal q) ω := by
        simpa [htime] using hq
      have hval : B (Real.toNNReal q) ω ≤ pathSupremum (B := B) t ω := by
        unfold pathSupremum
        exact le_csSup hbounded ⟨Real.toNNReal q, hqtime, rfl⟩
      exact lt_of_lt_of_le hqlevel hval
    · simp [htime] at hq

/-- Continuity makes the raw compact supremum event AE equal to its measurable
rational-time representative; no completeness is assumed. -/
theorem ae_pathSupremum_gt_rational
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (brownian : IsBrownianReal B P)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ) :
    {ω | a < pathSupremum (B := B) t ω} =ᵐ[P]
      bmpropRationalSupLevelEvent (B := B) t a := by
  filter_upwards [brownian.cont] with ω hcont
  exact propext (pathSupremum_gt_iff_rational t ht a ω hcont)

/-- The (ii) conclusion that the unit-interval supremum is positive almost
surely implies that its probabilities at levels `1/(n+1)` tend to one. This
is the first continuity-from-below step in item (iii). -/
theorem bmprop_unitSup_levelProbabilities_tendsto_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1) :
    Filter.Tendsto
      (fun n => P (bmpropRationalSupLevelEvent (B := B) 1 (bmpropTime n)))
      Filter.atTop (𝓝 1) := by
  let A : ℕ → Set Ω := fun n =>
    bmpropRationalSupLevelEvent (B := B) 1 (bmpropTime n)
  have hAMeas : ∀ n, MeasurableSet (A n) := by
    intro n
    exact bmpropRationalSupLevelEvent_measurable hadapt 1 (bmpropTime n)
  have hAMono : Monotone A := by
    intro n m hnm ω hω
    rw [mem_bmpropRationalSupLevelEvent_iff] at hω ⊢
    have hqLevel : bmpropTime m ≤ bmpropTime n := bmpropTime_antitone hnm
    rcases hω with ⟨q, hq0, hqt, hlevel⟩
    exact ⟨q, hq0, hqt, lt_of_le_of_lt (by exact_mod_cast hqLevel) hlevel⟩
  have hUnion : (⋃ n, A n) = rationalPositiveTimeEvent (B := B) 1 := by
    ext ω
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      rw [mem_bmpropRationalSupLevelEvent_iff] at hn
      obtain ⟨q, hq0, hqt, hlevel⟩ := hn
      rw [mem_rationalPositiveTimeEvent_iff]
      have hpos : 0 < B (Real.toNNReal q) ω :=
        lt_trans (by exact_mod_cast bmpropTime_pos n) hlevel
      exact ⟨q, hq0, hqt, hpos⟩
    · intro hω
      rw [mem_rationalPositiveTimeEvent_iff] at hω
      obtain ⟨q, hq0, hqt, hpos⟩ := hω
      let b : ℝ≥0 := Real.toNNReal (B (Real.toNNReal q) ω)
      have hbpos : 0 < b := Real.toNNReal_pos.mpr hpos
      obtain ⟨n, hn⟩ := exists_bmpropTime_le (b / 2) (half_pos hbpos)
      have hnlt : bmpropTime n < b := hn.trans_lt (half_lt_self hbpos)
      have hnltReal : (bmpropTime n : ℝ) < (b : ℝ) := by
        exact_mod_cast hnlt
      have hbcoe : (b : ℝ) = B (Real.toNNReal q) ω := by
        dsimp [b]
        exact Real.coe_toNNReal _ hpos.le
      have hnltR : (bmpropTime n : ℝ) < B (Real.toNNReal q) ω := by
        rw [← hbcoe]
        exact hnltReal
      exact Set.mem_iUnion.mpr ⟨n,
        (mem_bmpropRationalSupLevelEvent_iff 1 (bmpropTime n) ω).mpr
          ⟨q, hq0, hqt, hnltR⟩⟩
  have hsame : bmpropRationalSupLevelEvent (B := B) 1 0 =
      rationalPositiveTimeEvent (B := B) 1 := by
    ext ω
    simp [bmpropRationalSupLevelEvent, rationalPositiveTimeEvent]
  have hRawAE : positivePathSupremumEvent (B := B) 1 =ᵐ[P]
      rationalPositiveTimeEvent (B := B) 1 := by
    have hAE := ae_pathSupremum_gt_rational brownian 1 (by norm_num) 0
    simpa [positivePathSupremumEvent, hsame] using hAE
  have hUnionOne : P (⋃ n, A n) = 1 := by
    rw [hUnion, ← MeasureTheory.measure_congr hRawAE]
    exact hUnitSupPositive
  have hUnionMeas : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hAMeas
  have hTendsto := tendsto_measure_iUnion_atTop (μ := P) hAMono
  rw [hUnionOne] at hTendsto
  simpa [A, Function.comp_def] using hTendsto

/-- The compact scaling identity with the small-time thresholds from (ii).
The horizon is exactly their inverse square, as in `spacetimeinv`. -/
theorem bmprop_horizonSup_levelProbabilities_tendsto_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1) :
    Filter.Tendsto
      (fun n => P (bmpropRationalSupLevelEvent (B := B)
        ((bmpropTime n ^ 2)⁻¹) 1))
      Filter.atTop (𝓝 1) := by
  have hsmall := bmprop_unitSup_levelProbabilities_tendsto_one
    brownian hadapt hUnitSupPositive
  have heq (n : ℕ) :
      P (bmpropRationalSupLevelEvent (B := B) ((bmpropTime n ^ 2)⁻¹) 1) =
        P (bmpropRationalSupLevelEvent (B := B) 1 (bmpropTime n : ℝ)) := by
    have hcompact := bmprop_compactSup_scaling_probability brownian hadapt
      (bmpropTime n) (bmpropTime_pos n)
    have hlargeAE := ae_pathSupremum_gt_rational brownian
      ((bmpropTime n ^ 2)⁻¹)
      (inv_pos.mpr (pow_pos (bmpropTime_pos n) 2)) 1
    have hsmallAE := ae_pathSupremum_gt_rational brownian 1 (by norm_num)
      (bmpropTime n : ℝ)
    calc
      P (bmpropRationalSupLevelEvent (B := B) ((bmpropTime n ^ 2)⁻¹) 1) =
          P {ω | 1 < pathSupremum (B := B) ((bmpropTime n ^ 2)⁻¹) ω} :=
            (MeasureTheory.measure_congr hlargeAE).symm
      _ = P {ω | (bmpropTime n : ℝ) < pathSupremum (B := B) 1 ω} := hcompact.symm
      _ = P (bmpropRationalSupLevelEvent (B := B) 1 (bmpropTime n : ℝ)) :=
            MeasureTheory.measure_congr hsmallAE
  refine hsmall.congr' ?_
  filter_upwards [] with n
  exact (heq n).symm

/-- The positive-rational-time event that the path exceeds a fixed level at
some finite time. -/
def bmpropFiniteHorizonSupEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (a : ℝ) : Set Ω :=
  ⋃ q : ℚ, if 0 ≤ q then {ω | a < B (Real.toNNReal q) ω} else ∅

theorem mem_bmpropFiniteHorizonSupEvent_iff
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (a : ℝ) (ω : Ω) :
    ω ∈ bmpropFiniteHorizonSupEvent (B := B) a ↔
      ∃ q : ℚ, 0 ≤ q ∧ a < B (Real.toNNReal q) ω := by
  simp [bmpropFiniteHorizonSupEvent]

theorem bmpropFiniteHorizonSupEvent_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ t, Measurable[mΩ] (B t)) (a : ℝ) :
    @MeasurableSet Ω mΩ (bmpropFiniteHorizonSupEvent (B := B) a) := by
  unfold bmpropFiniteHorizonSupEvent
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq]
    exact measurableSet_Ioi.preimage (hadapt (Real.toNNReal q))
  · rw [ite_eq_right hq]
    simp

/-- The horizon events exhaust the finite positive-rational-time event. -/
theorem bmprop_horizonSup_iUnion_eq_finiteHorizonSup
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} :
    (⋃ n, bmpropRationalSupLevelEvent (B := B)
      ((bmpropTime n ^ 2)⁻¹) 1) = bmpropFiniteHorizonSupEvent (B := B) 1 := by
  ext ω
  rw [Set.mem_iUnion, mem_bmpropFiniteHorizonSupEvent_iff]
  constructor
  · rintro ⟨n, hω⟩
    rw [mem_bmpropRationalSupLevelEvent_iff] at hω
    rcases hω with ⟨q, hq0, hqt, hlevel⟩
    exact ⟨q, hq0, hlevel⟩
  · rintro ⟨q, hq0, hlevel⟩
    let x : ℝ≥0 := Real.toNNReal q
    have hxnonneg : (x : ℝ) ≥ 0 := x.2
    have hδ : 0 < (1 / (x + 1) : ℝ≥0) := by positivity
    obtain ⟨n, hn⟩ := exists_bmpropTime_le (1 / (x + 1)) hδ
    have hεpos := bmpropTime_pos n
    have hεle : (bmpropTime n : ℝ) ≤ 1 / ((x : ℝ) + 1) := by
      exact_mod_cast hn
    have hεRpos : 0 < (bmpropTime n : ℝ) := by exact_mod_cast hεpos
    have hprod : (x : ℝ) * (bmpropTime n : ℝ) ^ 2 ≤ 1 := by
      calc
        (x : ℝ) * (bmpropTime n : ℝ) ^ 2 ≤
            (x : ℝ) * (1 / ((x : ℝ) + 1)) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ hxnonneg
              exact pow_le_pow_left₀ (by positivity) hεle 2
        _ ≤ 1 := by
          have hxplus : 0 < (x : ℝ) + 1 := by linarith
          have hxprod : (x : ℝ) ≤ (x : ℝ) + 1 := by linarith
          have hfrac : (x : ℝ) / ((x : ℝ) + 1) ≤ 1 :=
            (div_le_one hxplus).2 hxprod
          have hinv : 1 / ((x : ℝ) + 1) ≤ 1 := by
            have hden : (1 : ℝ) ≤ (x : ℝ) + 1 := by linarith
            have hinv' :=
              one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden
            simpa using hinv'
          calc
            (x : ℝ) * (1 / ((x : ℝ) + 1)) ^ 2 ≤
                (x : ℝ) / ((x : ℝ) + 1) := by
                  calc
                    (x : ℝ) * (1 / ((x : ℝ) + 1)) ^ 2 =
                        ((x : ℝ) / ((x : ℝ) + 1)) *
                          (1 / ((x : ℝ) + 1)) := by ring
                    _ ≤ ((x : ℝ) / ((x : ℝ) + 1)) * 1 :=
                      mul_le_mul_of_nonneg_left hinv (by positivity)
                    _ = (x : ℝ) / ((x : ℝ) + 1) := by ring
            _ ≤ 1 := hfrac
    have hε2ne : (bmpropTime n : ℝ) ^ 2 ≠ 0 := by positivity
    have hxtime : (x : ℝ) ≤ ((bmpropTime n : ℝ) ^ 2)⁻¹ := by
      calc
        (x : ℝ) = (x : ℝ) *
            ((bmpropTime n : ℝ) ^ 2 * ((bmpropTime n : ℝ) ^ 2)⁻¹) := by
              rw [mul_inv_cancel₀ hε2ne]
              ring
        _ = ((x : ℝ) * (bmpropTime n : ℝ) ^ 2) *
              ((bmpropTime n : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ 1 * ((bmpropTime n : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hprod
                (inv_nonneg.mpr (sq_nonneg (bmpropTime n : ℝ)))
        _ = _ := by ring
    have hqt : x ≤ (bmpropTime n ^ 2)⁻¹ := by
      exact_mod_cast hxtime
    exact ⟨n, (mem_bmpropRationalSupLevelEvent_iff _ _ _).mpr
      ⟨q, hq0, hqt, hlevel⟩⟩

/-- Scaling and continuity from below yield probability one of exceeding one
at some finite time. This is the first infinite-horizon conclusion in (iii). -/
theorem bmprop_finiteHorizonSup_probability_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1) :
    P (bmpropFiniteHorizonSupEvent (B := B) 1) = 1 := by
  let A : ℕ → Set Ω := fun n =>
    bmpropRationalSupLevelEvent (B := B) ((bmpropTime n ^ 2)⁻¹) 1
  have hprob := bmprop_horizonSup_levelProbabilities_tendsto_one
    brownian hadapt hUnitSupPositive
  have hle : ∀ n, P (A n) ≤ P (bmpropFiniteHorizonSupEvent (B := B) 1) := by
    intro n
    apply measure_mono
    intro ω hω
    rw [← bmprop_horizonSup_iUnion_eq_finiteHorizonSup]
    exact Set.mem_iUnion.mpr ⟨n, hω⟩
  have hge : (1 : ℝ≥0∞) ≤ P (bmpropFiniteHorizonSupEvent (B := B) 1) :=
    le_of_tendsto' hprob (fun n => hle n)
  apply le_antisymm
  · calc
      P (bmpropFiniteHorizonSupEvent (B := B) 1) ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  · exact hge

/-- For a continuous path, exceeding a level at a finite real time is
equivalent to exceeding it at a nonnegative rational time. -/
theorem bmpropFiniteHorizonSupEvent_iff_exists_time
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (a : ℝ) (ω : Ω)
    (hcont : Continuous (B · ω)) :
    ω ∈ bmpropFiniteHorizonSupEvent (B := B) a ↔
      ∃ t : ℝ≥0, a < B t ω := by
  rw [mem_bmpropFiniteHorizonSupEvent_iff]
  constructor
  · rintro ⟨q, hq0, hqlevel⟩
    exact ⟨Real.toNNReal q, hqlevel⟩
  · rintro ⟨t, htlevel⟩
    let T : ℝ≥0 := t + 1
    let shifted : ℝ≥0 → Ω → ℝ := fun s _ => B s ω - a
    have hTpos : 0 < T := by dsimp [T]; positivity
    have htime : t ∈ Set.Icc (0 : ℝ≥0) T := by
      constructor
      · exact t.2
      · dsimp [T]
        exact le_add_of_nonneg_right (by norm_num)
    have hshifted : Continuous (shifted · ω) := by
      change Continuous (fun s : ℝ≥0 => B s ω - a)
      exact hcont.sub continuous_const
    have hpos : 0 < shifted t ω := by dsimp [shifted]; linarith
    obtain ⟨q, hq0, -, hqpos⟩ :=
      exists_rational_positive_time_of_continuous T hTpos ω hshifted htime hpos
    have hqlevel : a < B (Real.toNNReal q) ω := by
      dsimp [shifted] at hqpos
      linarith
    exact ⟨q, hq0, hqlevel⟩

/-- Brownian scaling transfers the level-one infinite-horizon conclusion to
every positive level, following the source's rescaling step. -/
theorem bmprop_finiteHorizonSup_probability_one_at_level
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1)
    (R : ℝ≥0) (hR : 0 < R) :
    P (bmpropFiniteHorizonSupEvent (B := B) (R : ℝ)) = 1 := by
  let c : ℝ≥0 := R ^ 2
  let C : ℝ≥0 → Ω → ℝ := fun t ω => (R : ℝ)⁻¹ * B (c * t) ω
  have hcpos : 0 < c := pow_pos hR 2
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hsqrt : Real.sqrt (c : ℝ) = (R : ℝ) := by
    rw [show (c : ℝ) = (R : ℝ) ^ 2 by simp [c],
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by exact_mod_cast hR.le)]
  have hC : IsBrownianReal C P := by
    simpa [C, c, hsqrt] using space_time_scaled_brownian brownian c hcne
  have hCmeas : ∀ t, Measurable (C t) := by
    intro t
    exact measurable_const.mul (hadapt (c * t))
  have hPathB : Measurable (fun ω t => B t ω) := measurable_pi_iff.mpr hadapt
  have hPathC : Measurable (fun ω t => C t ω) := measurable_pi_iff.mpr hCmeas
  have hPathLaw := brownian_pathMap_law_eq brownian hC hadapt hCmeas
  have hRatB : {ω | 0 < pathSupremum (B := B) 1 ω} =ᵐ[P]
      bmpropRationalSupLevelEvent (B := B) 1 0 := by
    filter_upwards [brownian.cont] with ω hω
    exact propext (pathSupremum_gt_iff_rational_aux 1 (by norm_num) 0 ω hω)
  have hRatC : {ω | 0 < pathSupremum (B := C) 1 ω} =ᵐ[P]
      bmpropRationalSupLevelEvent (B := C) 1 0 := by
    filter_upwards [hC.cont] with ω hω
    exact propext (pathSupremum_gt_iff_rational_aux 1 (by norm_num) 0 ω hω)
  have hRatLaw : P (bmpropRationalSupLevelEvent (B := C) 1 0) =
      P (bmpropRationalSupLevelEvent (B := B) 1 0) := by
    let E := bmpropPathSupLevelSet 1 0
    have hE : MeasurableSet E := bmpropPathSupLevelSet_measurable 1 0
    rw [bmpropRationalSupLevelEvent_eq_pathMap_preimage,
      bmpropRationalSupLevelEvent_eq_pathMap_preimage]
    rw [← Measure.map_apply hPathC hE, ← hPathLaw, Measure.map_apply hPathB hE]
  have hCunitPositive : P (positivePathSupremumEvent (B := C) 1) = 1 := by
    calc
      P (positivePathSupremumEvent (B := C) 1) =
          P (bmpropRationalSupLevelEvent (B := C) 1 0) :=
            MeasureTheory.measure_congr hRatC
      _ = P (bmpropRationalSupLevelEvent (B := B) 1 0) := hRatLaw
      _ = P {ω | 0 < pathSupremum (B := B) 1 ω} :=
            (MeasureTheory.measure_congr hRatB).symm
      _ = 1 := hUnitSupPositive
  have hCunit := bmprop_finiteHorizonSup_probability_one hC hCmeas hCunitPositive
  have hPathwise : ∀ ω, Continuous (B · ω) → Continuous (C · ω) →
      (ω ∈ bmpropFiniteHorizonSupEvent (B := B) (R : ℝ) ↔
        ω ∈ bmpropFiniteHorizonSupEvent (B := C) 1) := by
    intro ω hBcont hCcont
    rw [bmpropFiniteHorizonSupEvent_iff_exists_time (R : ℝ) ω hBcont,
      bmpropFiniteHorizonSupEvent_iff_exists_time 1 ω hCcont]
    have hRreal : 0 < (R : ℝ) := by exact_mod_cast hR
    constructor
    · rintro ⟨s, hs⟩
      let t : ℝ≥0 := c⁻¹ * s
      have htime : c * t = s := by
        dsimp [t]
        calc
          c * (c⁻¹ * s) = (c * c⁻¹) * s := by ring
          _ = s := by rw [mul_inv_cancel₀ hcne]; simp
      refine ⟨t, ?_⟩
      change 1 < (R : ℝ)⁻¹ * B (c * t) ω
      rw [htime]
      have hdiv : 1 < B s ω / (R : ℝ) := (one_lt_div₀ hRreal).2 hs
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    · rintro ⟨t, ht⟩
      refine ⟨c * t, ?_⟩
      have hCvalue : C t ω = (R : ℝ)⁻¹ * B (c * t) ω := rfl
      have hscaled : 1 < (R : ℝ)⁻¹ * B (c * t) ω := by
        simpa [hCvalue] using ht
      have hdiv : 1 < B (c * t) ω / (R : ℝ) := by
        simpa [div_eq_mul_inv, mul_comm] using hscaled
      exact (one_lt_div₀ hRreal).1 hdiv
  have hAE : bmpropFiniteHorizonSupEvent (B := B) (R : ℝ) =ᵐ[P]
      bmpropFiniteHorizonSupEvent (B := C) 1 := by
    filter_upwards [brownian.cont, hC.cont] with ω hBcont hCcont
    exact propext (hPathwise ω hBcont hCcont)
  calc
    P (bmpropFiniteHorizonSupEvent (B := B) (R : ℝ)) =
        P (bmpropFiniteHorizonSupEvent (B := C) 1) :=
          MeasureTheory.measure_congr hAE
    _ = 1 := hCunit

/-- Each positive integer level is exceeded at a finite time almost surely;
the negative half is obtained by applying the same source argument to `-B`. -/
theorem bmprop_allIntegerLevels_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1)
    (hNegUnitSupPositive :
      P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) = 1) :
    ∀ᵐ ω ∂P, (∀ n : ℕ,
        ω ∈ bmpropFiniteHorizonSupEvent (B := B) ((n + 1 : ℕ) : ℝ)) ∧
      (∀ n : ℕ,
        ω ∈ bmpropFiniteHorizonSupEvent (B := fun t ω => -B t ω)
          ((n + 1 : ℕ) : ℝ)) := by
  have hNeg : IsBrownianReal (fun t ω => -B t ω) P := brownian.neg
  have hNegMeas : ∀ t, Measurable (fun ω => -B t ω) := by
    intro t
    exact (hadapt t).neg
  have hPosEach : ∀ n, ∀ᵐ ω ∂P,
      ω ∈ bmpropFiniteHorizonSupEvent (B := B) ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hprob := bmprop_finiteHorizonSup_probability_one_at_level
      brownian hadapt hUnitSupPositive (n + 1 : ℝ≥0) (by positivity)
    have hmeas := bmpropFiniteHorizonSupEvent_measurable hadapt
      ((n + 1 : ℕ) : ℝ)
    apply ae_iff.mpr
    have hnull : P {ω | ¬ ω ∈ bmpropFiniteHorizonSupEvent (B := B)
        ((n + 1 : ℕ) : ℝ)} = 0 := by
      have hcompl : {ω | ¬ ω ∈ bmpropFiniteHorizonSupEvent (B := B)
          ((n + 1 : ℕ) : ℝ)} =
            (bmpropFiniteHorizonSupEvent (B := B) ((n + 1 : ℕ) : ℝ))ᶜ := by
        ext ω
        simp
      rw [hcompl, measure_compl hmeas (measure_ne_top P _), measure_univ]
      have hprob' : P (bmpropFiniteHorizonSupEvent (B := B)
          ((n + 1 : ℕ) : ℝ)) = 1 := by simpa [Nat.cast_add] using hprob
      rw [hprob']
      simp
    exact hnull
  have hNegEach : ∀ n, ∀ᵐ ω ∂P,
      ω ∈ bmpropFiniteHorizonSupEvent (B := fun t ω => -B t ω)
        ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hprob := bmprop_finiteHorizonSup_probability_one_at_level
      hNeg hNegMeas hNegUnitSupPositive (n + 1 : ℝ≥0) (by positivity)
    have hmeas := bmpropFiniteHorizonSupEvent_measurable hNegMeas
      ((n + 1 : ℕ) : ℝ)
    apply ae_iff.mpr
    have hnull : P {ω | ¬ ω ∈ bmpropFiniteHorizonSupEvent
        (B := fun t ω => -B t ω) ((n + 1 : ℕ) : ℝ)} = 0 := by
      have hcompl : {ω | ¬ ω ∈ bmpropFiniteHorizonSupEvent
          (B := fun t ω => -B t ω) ((n + 1 : ℕ) : ℝ)} =
            (bmpropFiniteHorizonSupEvent (B := fun t ω => -B t ω)
              ((n + 1 : ℕ) : ℝ))ᶜ := by
        ext ω
        simp
      rw [hcompl, measure_compl hmeas (measure_ne_top P _), measure_univ]
      have hprob' : P (bmpropFiniteHorizonSupEvent (B := fun t ω => -B t ω)
          ((n + 1 : ℕ) : ℝ)) = 1 := by simpa [Nat.cast_add] using hprob
      rw [hprob']
      simp
    exact hnull
  filter_upwards [ae_all_iff.mpr hPosEach, ae_all_iff.mpr hNegEach] with ω hPos hNeg
  exact ⟨hPos, hNeg⟩

/-- A continuous Brownian path makes arbitrarily large positive and negative
excursions after every finite time. This is the pathwise limsup/liminf content
of the final continuity argument in the source. -/
theorem bmprop_tailExcursions_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1)
    (hNegUnitSupPositive :
      P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) = 1) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ M : ℝ,
      (∃ t : ℝ≥0, T ≤ t ∧ M < B t ω) ∧
      (∃ t : ℝ≥0, T ≤ t ∧ B t ω < -M) := by
  filter_upwards [brownian.cont,
    bmprop_allIntegerLevels_ae brownian hadapt hUnitSupPositive hNegUnitSupPositive]
    with ω hcont hlevels
  intro T M
  let H : ℝ≥0 := T + 1
  have hHpos : 0 < H := by dsimp [H]; positivity
  let S : ℝ := pathSupremum (B := B) H ω
  obtain ⟨n, hn⟩ := exists_nat_gt (max M S)
  have hlevel : max M S < ((n + 1 : ℕ) : ℝ) := by
    have hnR : max M S < (n : ℝ) := by exact_mod_cast hn
    have hnSucc : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self n
    linarith
  have hposEvent := (mem_bmpropFiniteHorizonSupEvent_iff
    (B := B) ((n + 1 : ℕ) : ℝ) ω).1 (hlevels.1 n)
  obtain ⟨q, hq0, hqlevel⟩ := hposEvent
  let s : ℝ≥0 := Real.toNNReal q
  have hqlevel' : ((n + 1 : ℕ) : ℝ) < B s ω := by simpa [s] using hqlevel
  have hlevelS : S < ((n + 1 : ℕ) : ℝ) :=
    lt_of_le_of_lt (le_max_right M S) hlevel
  have hstime : S < B s ω := lt_trans hlevelS hqlevel
  have hsgt : H < s := by
    by_contra hnot
    have hsle : s ≤ H := le_of_not_gt hnot
    have hsup : ((n + 1 : ℕ) : ℝ) < S := by
      dsimp [S]
      exact (pathSupremum_gt_iff_exists_time H hHpos
        ((n + 1 : ℕ) : ℝ) ω hcont).2 ⟨s, ⟨s.2, hsle⟩, hqlevel'⟩
    linarith
  have hposTail : ∃ t : ℝ≥0, T ≤ t ∧ M < B t ω :=
    ⟨s, le_trans (by dsimp [H]; exact le_add_of_nonneg_right (by norm_num)) hsgt.le,
      lt_trans (lt_of_le_of_lt (le_max_left M S) hlevel) hqlevel'⟩
  -- The same compact-bound argument applied to `-B` gives the negative tail.
  let Sneg : ℝ := pathSupremum (B := fun t ω => -B t ω) H ω
  obtain ⟨nneg, hnneg⟩ := exists_nat_gt (max M Sneg)
  have hlevelneg : max M Sneg < ((nneg + 1 : ℕ) : ℝ) := by
    have hnR : max M Sneg < (nneg : ℝ) := by exact_mod_cast hnneg
    have hnSucc : (nneg : ℝ) < ((nneg + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self nneg
    linarith
  have hnegEvent := (mem_bmpropFiniteHorizonSupEvent_iff
    (B := fun t ω => -B t ω) ((nneg + 1 : ℕ) : ℝ) ω).1 (hlevels.2 nneg)
  obtain ⟨qneg, hqneg0, hqneglevel⟩ := hnegEvent
  let sneg : ℝ≥0 := Real.toNNReal qneg
  have hnegTime : ((nneg + 1 : ℕ) : ℝ) < -B sneg ω := by
    simpa [sneg] using hqneglevel
  have hnegTime' : ((nneg + 1 : ℕ) : ℝ) <
      (fun t : ℝ≥0 => -B t ω) sneg := by simpa using hnegTime
  have hcontneg : Continuous ((fun t : ℝ≥0 => -B t ω)) := by
    exact continuous_neg.comp hcont
  have hnegTail : ∃ t : ℝ≥0, T ≤ t ∧ B t ω < -M := by
    have hSneg : Sneg < -B sneg ω := by
      exact lt_trans (lt_of_le_of_lt (le_max_right M Sneg) hlevelneg) hnegTime
    have hsgtneg : H < sneg := by
      by_contra hnot
      have hsle : sneg ≤ H := le_of_not_gt hnot
      have hcompact := (pathSupremum_gt_iff_exists_time
        (B := fun t ω => -B t ω) H hHpos
        ((nneg + 1 : ℕ) : ℝ) ω hcontneg).2
        ⟨sneg, ⟨sneg.2, hsle⟩, hnegTime'⟩
      change ((nneg + 1 : ℕ) : ℝ) < Sneg at hcompact
      have hSneglt : Sneg < ((nneg + 1 : ℕ) : ℝ) :=
        lt_of_le_of_lt (le_max_right M Sneg) hlevelneg
      linarith
    refine ⟨sneg, le_trans (by dsimp [H]; exact le_add_of_nonneg_right (by norm_num)) hsgtneg.le, ?_⟩
    have hbound : M < -B sneg ω :=
      lt_trans (lt_of_le_of_lt (le_max_left M Sneg) hlevelneg) hnegTime
    linarith
  exact ⟨hposTail, hnegTail⟩

/-- Extended-real global path supremum, so unboundedness is an equality to
`⊤` rather than an informal statement about all finite levels. -/
noncomputable def bmpropGlobalSupremum
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω) : EReal :=
  sSup (Set.range fun t : ℝ≥0 => (B t ω : EReal))

/-- Extended-real global path infimum. -/
noncomputable def bmpropGlobalInfimum
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω) : EReal :=
  sInf (Set.range fun t : ℝ≥0 => (B t ω : EReal))

theorem bmpropGlobalSupremum_eq_top_of_unbounded
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hAbove : ∀ M : ℝ, ∃ t : ℝ≥0, M < B t ω) :
    bmpropGlobalSupremum (B := B) ω = ⊤ := by
  unfold bmpropGlobalSupremum
  apply sSup_eq_top.mpr
  intro a ha
  cases a using EReal.rec with
  | bot =>
      exact ⟨B 0 ω, ⟨0, rfl⟩, EReal.bot_lt_coe _⟩
  | coe x =>
      obtain ⟨t, ht⟩ := hAbove x
      exact ⟨B t ω, ⟨t, rfl⟩, EReal.coe_lt_coe_iff.mpr ht⟩
  | top => exact (lt_irrefl _ ha).elim

theorem bmpropGlobalInfimum_eq_bot_of_unbounded
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hBelow : ∀ M : ℝ, ∃ t : ℝ≥0, B t ω < M) :
    bmpropGlobalInfimum (B := B) ω = ⊥ := by
  unfold bmpropGlobalInfimum
  apply sInf_eq_bot.mpr
  intro a ha
  cases a using EReal.rec with
  | bot => exact (lt_irrefl _ ha).elim
  | coe x =>
      obtain ⟨t, ht⟩ := hBelow x
      exact ⟨B t ω, ⟨t, rfl⟩, EReal.coe_lt_coe_iff.mpr ht⟩
  | top =>
      exact ⟨B 0 ω, ⟨0, rfl⟩, EReal.coe_lt_top _⟩

private theorem exists_ereal_lt_real_of_lt_top (x : EReal) (hx : x < ⊤) :
    ∃ r : ℝ, x < (r : EReal) := by
  cases x using EReal.rec with
  | bot => exact ⟨0, EReal.bot_lt_coe _⟩
  | coe y => exact ⟨y + 1, EReal.coe_lt_coe_iff.mpr (lt_add_one y)⟩
  | top => exact (lt_irrefl _ hx).elim

private theorem exists_real_lt_ereal_of_bot_lt (x : EReal) (hx : ⊥ < x) :
    ∃ r : ℝ, (r : EReal) < x := by
  cases x using EReal.rec with
  | bot => exact (lt_irrefl _ hx).elim
  | coe y => exact ⟨y - 1, EReal.coe_lt_coe_iff.mpr (sub_one_lt y)⟩
  | top => exact ⟨0, EReal.coe_lt_top _⟩

/-- The tail-excursion property gives the literal source limsup equality in
extended reals. -/
theorem bmprop_limsup_eq_top_of_tailExcursions
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hAbove : ∀ T : ℝ≥0, ∀ M : ℝ,
      ∃ t : ℝ≥0, T ≤ t ∧ M < B t ω) :
    Filter.limsup (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop = ⊤ := by
  rw [Filter.limsup_eq, sInf_eq_top]
  intro a ha
  by_contra hne
  have hlt : a < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨M, hMa⟩ := exists_ereal_lt_real_of_lt_top a hlt
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ha
  obtain ⟨t, hTt, hMt⟩ := hAbove T M
  have hta : (B t ω : EReal) ≤ a := hT t hTt
  exact (not_lt_of_ge hta) (lt_trans hMa (EReal.coe_lt_coe_iff.mpr hMt))

/-- The tail-excursion property gives the literal source liminf equality in
extended reals. -/
theorem bmprop_liminf_eq_bot_of_tailExcursions
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hBelow : ∀ T : ℝ≥0, ∀ M : ℝ,
      ∃ t : ℝ≥0, T ≤ t ∧ B t ω < M) :
    Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop = ⊥ := by
  rw [Filter.liminf_eq, sSup_eq_bot]
  intro a ha
  by_contra hne
  have hbot : ⊥ < a := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨M, hMa⟩ := exists_real_lt_ereal_of_bot_lt a hbot
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ha
  obtain ⟨t, hTt, hMt⟩ := hBelow T M
  have hat : a ≤ (B t ω : EReal) := hT t hTt
  exact (not_lt_of_ge hat) (lt_trans (EReal.coe_lt_coe_iff.mpr hMt) hMa)

/-- The source identities equating the global supremum/infimum with the
limsup/liminf at infinity, on every path satisfying the two tail conclusions. -/
theorem bmprop_globalSupInf_eq_limsup_liminf_of_tailExcursions
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hExc : ∀ T : ℝ≥0, ∀ M : ℝ,
      (∃ t : ℝ≥0, T ≤ t ∧ M < B t ω) ∧
      (∃ t : ℝ≥0, T ≤ t ∧ B t ω < -M)) :
    bmpropGlobalSupremum (B := B) ω =
        Filter.limsup (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop ∧
      bmpropGlobalInfimum (B := B) ω =
        Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop := by
  have hAbove : ∀ M : ℝ, ∃ t : ℝ≥0, M < B t ω :=
    fun M => ⟨(hExc 0 M).1.choose, (hExc 0 M).1.choose_spec.2⟩
  have hBelow : ∀ M : ℝ, ∃ t : ℝ≥0, B t ω < M := by
    intro M
    obtain ⟨t, ht, hneg⟩ := (hExc 0 (-M)).2
    exact ⟨t, by linarith⟩
  have hGlobSup := bmpropGlobalSupremum_eq_top_of_unbounded ω hAbove
  have hGlobInf := bmpropGlobalInfimum_eq_bot_of_unbounded ω hBelow
  have hLimsup := bmprop_limsup_eq_top_of_tailExcursions ω
    (fun T M => (hExc T M).1)
  have hLiminf := bmprop_liminf_eq_bot_of_tailExcursions ω
    (fun T M => by
      obtain ⟨t, htT, htM⟩ := (hExc T (-M)).2
      exact ⟨t, htT, by linarith⟩)
  exact ⟨hGlobSup.trans hLimsup.symm, hGlobInf.trans hLiminf.symm⟩

/-- Explicit almost-sure global unboundedness and the source's limit-at-infinity
equalities, retaining the item-(ii) input interfaces. -/
theorem bmprop_globalSupInf_and_limsup_liminf_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (hUnitSupPositive : P (positivePathSupremumEvent (B := B) 1) = 1)
    (hNegUnitSupPositive :
      P (positivePathSupremumEvent (B := fun t ω => -B t ω) 1) = 1) :
    ∀ᵐ ω ∂P,
      bmpropGlobalSupremum (B := B) ω = ⊤ ∧
      bmpropGlobalInfimum (B := B) ω = ⊥ ∧
      bmpropGlobalSupremum (B := B) ω =
        Filter.limsup (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop ∧
      bmpropGlobalInfimum (B := B) ω =
        Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) Filter.atTop := by
  filter_upwards [bmprop_tailExcursions_ae brownian hadapt
    hUnitSupPositive hNegUnitSupPositive] with ω hExc
  have hAbove : ∀ M : ℝ, ∃ t : ℝ≥0, M < B t ω :=
    fun M => ⟨(hExc 0 M).1.choose, (hExc 0 M).1.choose_spec.2⟩
  have hBelow : ∀ M : ℝ, ∃ t : ℝ≥0, B t ω < M := by
    intro M
    obtain ⟨t, ht, hneg⟩ := (hExc 0 (-M)).2
    exact ⟨t, by linarith⟩
  have hGlobSup := bmpropGlobalSupremum_eq_top_of_unbounded ω hAbove
  have hGlobInf := bmpropGlobalInfimum_eq_bot_of_unbounded ω hBelow
  have hEqualities := bmprop_globalSupInf_eq_limsup_liminf_of_tailExcursions ω hExc
  exact ⟨hGlobSup, hGlobInf, hEqualities.1, hEqualities.2⟩

end ProSto.Brownian
