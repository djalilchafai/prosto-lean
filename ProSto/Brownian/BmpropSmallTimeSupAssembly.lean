import Mathlib
import ProSto.Brownian.BmpropPositiveMarginalHalf
import ProSto.Brownian.BmpropRationalSupEvent
import ProSto.Brownian.BmpropSmallTimeSupZeroOne

/-!
# Assembly of the Brownian small-time positive-supremum argument

Source: `ch-brownien.tex`, proof of `bmprop` (ii), lines 655–668. This module
assembles the course's order: events on `[0,1/(n+1)]`, the one-time Gaussian
lower bound, continuity from above, then Blumenthal's zero-one law. Filtration
adaptation and the zero-one law remain explicit inputs because
`IsBrownianReal` supplies neither. The raw continuous-supremum conclusion is
obtained only up to AE equality; this module does not assume completeness.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The positive times `1/(n+1)` used to index the decreasing events. -/
noncomputable def bmpropTime (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (1 / ((n + 1 : ℕ) : ℝ))

theorem bmpropTime_antitone : Antitone bmpropTime := by
  intro n m hnm
  apply Real.toNNReal_mono
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (Nat.add_le_add_right hnm 1)

/-- Rational positive-supremum events at the source times `1/(n+1)`. -/
noncomputable def bmpropRationalEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (n : ℕ) : Set Ω :=
  rationalPositiveTimeEvent (B := B) (bmpropTime n)

/-- The source event defined with the ordinary continuous path supremum. -/
noncomputable def bmpropRawSupremumEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (n : ℕ) : Set Ω :=
  positivePathSupremumEvent (B := B) (bmpropTime n)

theorem bmpropTime_pos (n : ℕ) : 0 < bmpropTime n := by
  apply Real.toNNReal_pos.mpr
  positivity

/-- The reciprocal sequence is cofinal at zero: below every positive time
    there is a source time `1/(n+1)`. -/
theorem exists_bmpropTime_le (t : ℝ≥0) (ht : 0 < t) :
    ∃ n, bmpropTime n ≤ t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t : ℝ))
  have hden : (1 / (t : ℝ)) < (n + 1 : ℝ) := by
    exact lt_trans hn (by norm_num)
  have hsmall : 1 / ((n + 1 : ℕ) : ℝ) < t := by
    have hrecip := one_div_lt_one_div_of_lt (by positivity : 0 < (1 / (t : ℝ))) hden
    simpa [one_div_one_div] using hrecip
  exact ⟨n, Real.toNNReal_le_iff_le_coe.mpr (le_of_lt hsmall)⟩

/-- The event family decreases as the time intervals shrink. -/
theorem bmpropRationalEvent_antitone
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} :
    Antitone (bmpropRationalEvent (B := B)) := by
  intro n m hnm ω hω
  change ω ∈ rationalPositiveTimeEvent (B := B) (bmpropTime m) at hω
  change ω ∈ rationalPositiveTimeEvent (B := B) (bmpropTime n)
  rw [mem_rationalPositiveTimeEvent_iff] at hω ⊢
  rcases hω with ⟨q, hq0, hqt, hpos⟩
  refine ⟨q, hq0, ?_, hpos⟩
  exact le_trans hqt (Real.toNNReal_mono (by
    have hden : (n + 1 : ℕ) ≤ m + 1 := Nat.add_le_add_right hnm 1
    have hdenR : (n + 1 : ℕ) < (m + 1 : ℕ) + 1 := by omega
    have hdenR' : ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hden
    exact one_div_le_one_div_of_le (by positivity) hdenR'))

/-- Each event contains positivity of the Brownian value at the right endpoint. -/
theorem bmprop_endpoint_event_subset
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (n : ℕ) :
    {ω | 0 < B (bmpropTime n) ω} ⊆ bmpropRationalEvent (B := B) n := by
  intro ω hω
  change ω ∈ rationalPositiveTimeEvent (B := B) (bmpropTime n)
  rw [mem_rationalPositiveTimeEvent_iff]
  let q : ℚ := 1 / ((n + 1 : ℕ) : ℚ)
  have hq0 : 0 ≤ q := by positivity
  have hqtime : Real.toNNReal q = bmpropTime n := by
    apply Subtype.ext
    change (Real.toNNReal (q : ℝ) : ℝ) =
      (Real.toNNReal (1 / ((n + 1 : ℕ) : ℝ)) : ℝ)
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq0),
      Real.coe_toNNReal _ (by positivity)]
    norm_num [q]
  exact ⟨q, hq0, by rw [hqtime], by simpa [hqtime] using hω⟩

/-- Every rational event has probability at least one half, by the Gaussian
    marginal at its right endpoint. -/
theorem bmpropRationalEvent_half_lower_bound
    {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (brownian : IsBrownianReal B P) (n : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤ P (bmpropRationalEvent (B := B) n) := by
  have ht : bmpropTime n ≠ 0 := ne_of_gt (by
    apply Real.toNNReal_pos.mpr
    positivity)
  have hMarg := brownian_positive_marginal_half brownian (bmpropTime n) ht
  have hle : P {ω | 0 < B (bmpropTime n) ω} ≤
      P (bmpropRationalEvent (B := B) n) :=
    measure_mono (bmprop_endpoint_event_subset (B := B) n)
  simpa [hMarg] using hle

/-- The zero-plus sigma-algebra represented by the decreasing sequence of
    source times `1/(n+1)`. -/
@[instance_reducible]
noncomputable def bmpropF0plus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : MeasureTheory.Filtration ℝ≥0 mΩ) : MeasurableSpace Ω :=
  ⨅ n, F (bmpropTime n)

/-- The source convention `F_{0+} = ⋂_{t>0} F_t`. -/
@[instance_reducible]
noncomputable def bmpropF0plusAll {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : MeasureTheory.Filtration ℝ≥0 mΩ) : MeasurableSpace Ω :=
  ⨅ t : {t : ℝ≥0 // 0 < t}, F t

/-- The sequence `1/(n+1)` is cofinal, so its decreasing intersection of
    sigma-algebras is exactly the source's intersection over all `t>0`. -/
theorem bmpropF0plus_eq_all
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : MeasureTheory.Filtration ℝ≥0 mΩ) :
    bmpropF0plus F = bmpropF0plusAll F := by
  apply MeasurableSpace.ext
  intro s
  change MeasurableSet[⨅ n, F (bmpropTime n)] s ↔
    MeasurableSet[⨅ t : {t : ℝ≥0 // 0 < t}, F t] s
  rw [MeasurableSpace.measurableSet_iInf, MeasurableSpace.measurableSet_iInf]
  constructor
  · intro h t
    obtain ⟨n, hnt⟩ := exists_bmpropTime_le t.1 t.2
    exact F.mono hnt _ (h n)
  · intro h n
    exact h ⟨bmpropTime n, bmpropTime_pos n⟩

theorem bmpropRationalEvent_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ s, Measurable[F s] (B s)) (n : ℕ) :
    MeasurableSet[F (bmpropTime n)] (bmpropRationalEvent (B := B) n) := by
  change MeasurableSet[F (bmpropTime n)]
    (rationalPositiveTimeEvent (B := B) (bmpropTime n))
  exact measurable_rationalPositiveTimeEvent F (bmpropTime n) hadapt

/-- The intersection of the decreasing rational events is measurable at every
    positive time in the sequence: later events are measurable there, and the
    earlier events are redundant by antitonicity. -/
theorem bmpropRationalIntersection_measurable_at
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ s, Measurable[F s] (B s)) (k : ℕ) :
    MeasurableSet[F (bmpropTime k)] (⋂ n, bmpropRationalEvent (B := B) n) := by
  have htail : (⋂ n, bmpropRationalEvent (B := B) n) =
      ⋂ n, if k ≤ n then bmpropRationalEvent (B := B) n else Set.univ := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro h n
      by_cases hkn : k ≤ n
      · simpa [hkn] using h n
      · simp [hkn]
    · intro h n
      by_cases hkn : k ≤ n
      · simpa [hkn] using h n
      · have hnk : n ≤ k := le_of_not_ge hkn
        have hk : ω ∈ bmpropRationalEvent (B := B) k := by simpa using h k
        exact bmpropRationalEvent_antitone (B := B) hnk hk
  rw [htail]
  apply MeasurableSet.iInter
  intro n
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn]
    exact F.mono (bmpropTime_antitone hkn) _
      (bmpropRationalEvent_measurable F hadapt n)
  · rw [ite_eq_right hkn]
    exact MeasurableSet.univ

/-- The intersection event belongs to the decreasing-limit sigma-algebra
    `F_{0+}`. -/
theorem bmpropRationalIntersection_measurable_F0plus
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ s, Measurable[F s] (B s)) :
    MeasurableSet[bmpropF0plus F]
      (⋂ n, bmpropRationalEvent (B := B) n) := by
  change MeasurableSet[⨅ n, F (bmpropTime n)]
    (⋂ n, bmpropRationalEvent (B := B) n)
  rw [MeasurableSpace.measurableSet_iInf]
  exact bmpropRationalIntersection_measurable_at F hadapt

/-- `F_{0+}` is a sub-sigma-algebra of the ambient measurable space. -/
theorem bmpropF0plus_le_ambient
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : MeasureTheory.Filtration ℝ≥0 mΩ) : bmpropF0plus F ≤ mΩ := by
  intro s hs
  change MeasurableSet[⨅ n, F (bmpropTime n)] s at hs
  rw [MeasurableSpace.measurableSet_iInf] at hs
  exact F.le (bmpropTime 0) _ (hs 0)

/-- Continuity from above and Blumenthal's zero-one law complete the rational
    event argument. Adaptation and the zero-one law are explicit premises. -/
theorem probability_bmpropRationalIntersection_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {brownian : IsBrownianReal B P}
    (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ s, Measurable[F s] (B s))
    (hZeroOne : ∀ E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plusAll F] E → P E = 0 ∨ P E = 1) :
    P (⋂ n, bmpropRationalEvent (B := B) n) = 1 := by
  have hZeroOneSeq : ∀ E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plus F] E → P E = 0 ∨ P E = 1 := by
    intro E hE hE0
    have hE0All : MeasurableSet[bmpropF0plusAll F] E := by
      rw [← bmpropF0plus_eq_all F]
      exact hE0
    exact hZeroOne E hE hE0All
  exact probability_iInter_eq_one_of_half_and_zeroOne
    P (bmpropF0plus F) (bmpropF0plus_le_ambient F)
    (bmpropRationalEvent (B := B))
    (fun n ↦ F.le (bmpropTime n) _ (bmpropRationalEvent_measurable F hadapt n))
    (bmpropRationalEvent_antitone (B := B))
    (bmpropRationalEvent_half_lower_bound brownian)
    (bmpropRationalIntersection_measurable_F0plus F hadapt)
    hZeroOneSeq

/-- Almost sure continuity identifies the source's intersection of raw
    supremum events with the measurable rational-event intersection. The use
    of `measure_congr` is valid without completing the ambient sigma-algebra;
    no measurability claim for the raw intersection is made. -/
theorem ae_bmpropRawIntersection_eq_rationalIntersection
    {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (brownian : IsBrownianReal B P) :
    (⋂ n, bmpropRawSupremumEvent (B := B) n) =ᵐ[P]
      (⋂ n, bmpropRationalEvent (B := B) n) := by
  filter_upwards [brownian.cont] with ω hcont
  simp only [Set.mem_iInter]
  constructor
  · intro h n
    exact (positivePathSupremumEvent_iff_rational (bmpropTime n)
      (bmpropTime_pos n) ω hcont).mp (h n)
  · intro h n
    exact (positivePathSupremumEvent_iff_rational (bmpropTime n)
      (bmpropTime_pos n) ω hcont).mpr (h n)

/-- The course's raw supremum intersection has probability one, assembled from
    the rational representative. Adaptation and Blumenthal's zero-one law are
    explicit; only probability, not measurability of the raw event, is claimed.
-/
theorem probability_bmpropRawIntersection_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (brownian : IsBrownianReal B P)
    (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ s, Measurable[F s] (B s))
    (hZeroOne : ∀ E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plusAll F] E → P E = 0 ∨ P E = 1) :
    P (⋂ n, bmpropRawSupremumEvent (B := B) n) = 1 := by
  rw [MeasureTheory.measure_congr (ae_bmpropRawIntersection_eq_rationalIntersection brownian)]
  exact probability_bmpropRationalIntersection_eq_one (P := P) (brownian := brownian)
    F hadapt hZeroOne

end ProSto.Brownian
