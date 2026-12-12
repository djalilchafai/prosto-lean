import ProSto.Conditioning.SourceSphereHaarEquatorNull
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact-sphere Borel–Kolmogorov example for
`ch-conditionnement.tex:claim-991-161`, lines 991–1012.

The ordinary latitude bands give conditional longitude probability 1/2.
For a second family, use a broad latitude band on the positive-longitude
hemisphere and an adaptively thinner positive band on the other hemisphere.
Both families contain neighborhoods of the same equator and shrink to it, but
the second conditional probability tends to 1. The thin widths are chosen by
continuity from above, so no unproved spherical area-coordinate formula is
used. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Conditioning

noncomputable abbrev sourceSphere3Measure : Measure (Metric.sphere (0 : SourceSphere3) 1) :=
  (volume : Measure SourceSphere3).toSphere

def sourceSphere3EquatorForConditioning : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  {x | x.1.ofLp 2 = 0}

noncomputable def sourceSphere3LatitudeBandMass (n : ℕ) : ℝ≥0∞ :=
  sourceSphere3Measure (sourceSphere3LatitudeBandAt n)

private theorem sourceSphere3LatitudeRadius_antitone :
    Antitone sourceSphere3LatitudeRadius := by
  intro m n hmn
  dsimp [sourceSphere3LatitudeRadius]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hmn 2

private theorem sourceSphere3LatitudeBandAt_antitone :
    Antitone sourceSphere3LatitudeBandAt := by
  intro m n hmn x hx
  have hr := sourceSphere3LatitudeRadius_antitone hmn
  change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n at hx
  change |x.1.ofLp 2| < sourceSphere3LatitudeRadius m
  exact lt_of_lt_of_le hx hr

private theorem sourceSphere3LatitudeBandAt_iInter_eq_equator :
    (⋂ n, sourceSphere3LatitudeBandAt n) = sourceSphere3EquatorForConditioning := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx
    change x.1.ofLp 2 = 0
    by_contra hne
    have hpos : 0 < |x.1.ofLp 2| := abs_pos.mpr hne
    obtain ⟨N, hN⟩ :=
      (sourceSphere3LatitudeRadius_tendsto_zero.eventually (Iio_mem_nhds hpos))
        |> (eventually_atTop.1)
    have hband := hx N
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius N at hband
    exact (lt_asymm hband (hN N le_rfl)).elim
  · intro hx n
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n
    rw [show x.1.ofLp 2 = 0 by simpa [sourceSphere3EquatorForConditioning] using hx]
    simpa [sourceSphere3LatitudeRadius] using
      (one_div_pos.mpr (show 0 < (n : ℝ) + 2 by positivity))

theorem sourceSphere3LatitudeBandAt_mass_tendsto_zero :
    Tendsto sourceSphere3LatitudeBandMass atTop (𝓝 0) := by
  have hmeas : ∀ n, NullMeasurableSet (sourceSphere3LatitudeBandAt n)
      sourceSphere3Measure := by
    intro n
    exact (sourceSphere3LatitudeBand_isOpen _).measurableSet.nullMeasurableSet
  have hfinite : ∃ n, sourceSphere3Measure (sourceSphere3LatitudeBandAt n) ≠ ∞ := by
    exact ⟨0, ne_of_lt (measure_lt_top _ _)⟩
  have hlim := tendsto_measure_iInter_atTop hmeas
    sourceSphere3LatitudeBandAt_antitone hfinite
  rw [sourceSphere3LatitudeBandAt_iInter_eq_equator] at hlim
  have hzero : sourceSphere3Measure sourceSphere3EquatorForConditioning = 0 :=
    sourceSphere3_equator_has_zero_toSphere_measure
  change Tendsto (fun n => sourceSphere3Measure (sourceSphere3LatitudeBandAt n))
    atTop (𝓝 (sourceSphere3Measure sourceSphere3EquatorForConditioning)) at hlim
  rw [hzero] at hlim
  change Tendsto (fun n => sourceSphere3Measure (sourceSphere3LatitudeBandAt n))
    atTop (𝓝 0)
  exact hlim

private theorem sourceSphere3LatitudeBandAt_mass_pos (n : ℕ) :
    0 < sourceSphere3LatitudeBandMass n :=
  sourceSphere3LatitudeBandAt_has_positive_measure n

private theorem sourceSphere3LatitudeBandAt_mass_ne_top (n : ℕ) :
    sourceSphere3LatitudeBandMass n ≠ ∞ :=
  ne_of_lt (measure_lt_top _ _)

private theorem sourceSphere3LatitudeBandAt_mass_toReal_tendsto_zero :
    Tendsto (fun n => (sourceSphere3LatitudeBandMass n).toReal)
      atTop (𝓝 0) := by
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    sourceSphere3LatitudeBandAt_mass_tendsto_zero

private theorem sourceSphere3NarrowIndex_exists (n : ℕ) :
    ∃ k, n ≤ k ∧
      (sourceSphere3LatitudeBandMass k).toReal <
        (sourceSphere3LatitudeBandMass n).toReal / ((n : ℝ) + 1) := by
  have htarget : 0 <
      (sourceSphere3LatitudeBandMass n).toReal / ((n : ℝ) + 1) := by
    have hm : 0 < (sourceSphere3LatitudeBandMass n).toReal :=
      ENNReal.toReal_pos (ne_of_gt (sourceSphere3LatitudeBandAt_mass_pos n))
        (sourceSphere3LatitudeBandAt_mass_ne_top n)
    exact div_pos hm (by positivity)
  have hevent : ∀ᶠ k : ℕ in atTop,
      (sourceSphere3LatitudeBandMass k).toReal <
        (sourceSphere3LatitudeBandMass n).toReal / ((n : ℝ) + 1) :=
    sourceSphere3LatitudeBandAt_mass_toReal_tendsto_zero.eventually
      (Iio_mem_nhds htarget)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  exact ⟨max n N, le_max_left _ _, hN _ (le_max_right _ _)⟩

noncomputable def sourceSphere3NarrowIndex (n : ℕ) : ℕ :=
  Classical.choose (sourceSphere3NarrowIndex_exists n)

theorem sourceSphere3NarrowIndex_spec (n : ℕ) :
    n ≤ sourceSphere3NarrowIndex n ∧
      (sourceSphere3LatitudeBandMass (sourceSphere3NarrowIndex n)).toReal <
        (sourceSphere3LatitudeBandMass n).toReal / ((n : ℝ) + 1) :=
  Classical.choose_spec (sourceSphere3NarrowIndex_exists n)

noncomputable def sourceSphere3LongitudeWeightedBandAt (n : ℕ) :
    Set (Metric.sphere (0 : SourceSphere3) 1) :=
  (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf) ∪
    (sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ∩
      {x | x.1.ofLp 0 ≤ 0})

theorem sourceSphere3LongitudeWeightedBandAt_contains_latitudeBandAt (n : ℕ) :
    sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ⊆
      sourceSphere3LongitudeWeightedBandAt n := by
  intro x hx
  by_cases hp : 0 < x.1.ofLp 0
  · apply Or.inl
    constructor
    · have hrad := sourceSphere3LatitudeRadius_antitone
        (sourceSphere3NarrowIndex_spec n).1
      change |x.1.ofLp 2| < sourceSphere3LatitudeRadius
        (sourceSphere3NarrowIndex n) at hx
      change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n
      exact lt_of_lt_of_le hx hrad
    · exact hp
  · exact Or.inr ⟨hx, le_of_not_gt hp⟩

theorem sourceSphere3LongitudeWeightedBandAt_positive :
    ∀ n, 0 < sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n) := by
  intro n
  have hsub : sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf ⊆
      sourceSphere3LongitudeWeightedBandAt n := by
    intro x hx
    exact Or.inl hx
  exact lt_of_lt_of_le (sourceSphere3_latitudePositiveHalf_has_positive_measure _ (by
    dsimp [sourceSphere3LatitudeRadius]
    positivity)) (measure_mono hsub)

theorem sourceSphere3LongitudeWeightedBandAt_shrinks :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      sourceSphere3LongitudeWeightedBandAt n ⊆
        {x | |x.1.ofLp 2| < ε} := by
  intro ε hε
  have hsmall : ∀ᶠ n : ℕ in atTop,
      sourceSphere3LatitudeRadius n < ε :=
    sourceSphere3LatitudeRadius_tendsto_zero.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  intro x hx
  rcases hx with hpos | hthin
  · have hposBand : x ∈ sourceSphere3LatitudeBandAt n := hpos.1
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n at hposBand
    exact lt_trans hposBand hn
  · have hthinBand : x ∈
      sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) := hthin.1
    change |x.1.ofLp 2| <
      sourceSphere3LatitudeRadius (sourceSphere3NarrowIndex n) at hthinBand
    have hrad := sourceSphere3LatitudeRadius_antitone
      (sourceSphere3NarrowIndex_spec n).1
    exact lt_of_lt_of_le hthinBand (le_trans hrad (le_of_lt hn))

theorem sourceSphere3LongitudeWeightedBandAt_iInter_eq_equator :
    (⋂ n, sourceSphere3LongitudeWeightedBandAt n) =
      sourceSphere3EquatorForConditioning := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx
    by_contra hne
    have hε : 0 < |x.1.ofLp 2| := abs_pos.mpr hne
    have hev := sourceSphere3LongitudeWeightedBandAt_shrinks
      (|x.1.ofLp 2|) hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hcoord : |x.1.ofLp 2| < |x.1.ofLp 2| := hN N le_rfl (hx N)
    exact (lt_irrefl _ hcoord).elim
  · intro hx n
    change x.1.ofLp 2 = 0 at hx
    change x ∈ sourceSphere3LongitudeWeightedBandAt n
    by_cases hp : 0 < x.1.ofLp 0
    · apply Or.inl
      constructor
      · change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n
        simpa [hx, sourceSphere3LatitudeRadius] using
          (one_div_pos.mpr (show 0 < (n : ℝ) + 2 by positivity))
      · exact hp
    · apply Or.inr
      constructor
      · change |x.1.ofLp 2| <
          sourceSphere3LatitudeRadius (sourceSphere3NarrowIndex n)
        simpa [hx, sourceSphere3LatitudeRadius] using
          (one_div_pos.mpr (show 0 < ((sourceSphere3NarrowIndex n : ℕ) : ℝ) + 2 by positivity))
      · exact le_of_not_gt hp

private theorem sourceSphere3LatitudeBandAt_nonpos_measure_eq_positive (n : ℕ) :
    sourceSphere3Measure
      (sourceSphere3LatitudeBandAt n ∩ {x | x.1.ofLp 0 ≤ 0}) =
    sourceSphere3Measure
      (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf) := by
  let N := sourceSphere3LatitudeBandAt n ∩ sourceSphere3NegativeHalf
  let Z := sourceSphere3LatitudeBandAt n ∩ sourceSphere3ZeroMeridian
  have hdecomp : sourceSphere3LatitudeBandAt n ∩ {x | x.1.ofLp 0 ≤ 0} = N ∪ Z := by
    ext x
    simp only [mem_inter_iff, mem_union]
    constructor
    · rintro ⟨hx, hnonpos⟩
      change x.1.ofLp 0 ≤ 0 at hnonpos
      by_cases hz : x.1.ofLp 0 = 0
      · exact Or.inr ⟨hx, hz⟩
      · exact Or.inl ⟨hx, lt_of_le_of_ne hnonpos hz⟩
    · rintro (⟨hx, hneg⟩ | ⟨hx, hz⟩)
      · change x.1.ofLp 0 < 0 at hneg
        exact ⟨hx, le_of_lt hneg⟩
      · exact ⟨hx, hz.le⟩
  have hdisj : Disjoint N Z := by
    rw [Set.disjoint_left]
    intro x hx hz
    exact (ne_of_lt hx.2) hz.2
  have hmeasZ : MeasurableSet Z := by
    have hcoord : Continuous (fun x : Metric.sphere (0 : SourceSphere3) 1 => x.1.ofLp 0) :=
      (continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtypeVal)
    exact (sourceSphere3LatitudeBand_isOpen _).measurableSet.inter
      (isClosed_eq hcoord continuous_const).measurableSet
  have hzero : sourceSphere3Measure Z = 0 :=
    measure_mono_null (by intro x hx; exact hx.2)
      sourceSphere3_zeroMeridian_has_zero_measure
  rw [hdecomp, measure_union hdisj hmeasZ, hzero, add_zero]
  change sourceSphere3Measure N =
    sourceSphere3Measure (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf)
  simpa [N, sourceSphere3LatitudeBandAt] using
    sourceSphere3_antipode_latitude_halves_equal
      (sourceSphere3LatitudeRadius n) |>.symm

private theorem sourceSphere3LongitudeWeightedBandAt_conditional_ratio (n : ℕ) :
    (sourceSphere3Measure
      (sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
      (sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n)).toReal =
    (sourceSphere3LatitudeBandMass n).toReal /
      ((sourceSphere3LatitudeBandMass n).toReal +
        (sourceSphere3LatitudeBandMass (sourceSphere3NarrowIndex n)).toReal) := by
  let A := sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf
  let B := sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ∩
    {x | x.1.ofLp 0 ≤ 0}
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hp : 0 < x.1.ofLp 0 := hxA.2
    have hn : x.1.ofLp 0 ≤ 0 := hxB.2
    exact (not_lt_of_ge hn hp).elim
  have hmeasB : MeasurableSet B := by
    have hcoord : Continuous (fun x : Metric.sphere (0 : SourceSphere3) 1 => x.1.ofLp 0) :=
      (continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtypeVal)
    exact (sourceSphere3LatitudeBand_isOpen _).measurableSet.inter
      (isClosed_le hcoord continuous_const).measurableSet
  have hnum : sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf = A := by
    ext x
    simp only [sourceSphere3LongitudeWeightedBandAt, mem_inter_iff, mem_union]
    constructor
    · rintro ⟨h | h, hp⟩
      · exact h
      · have hnonpos : x.1.ofLp 0 ≤ 0 := by simpa using h.2
        have hpositive : 0 < x.1.ofLp 0 := by
          change x ∈ sourceSphere3PositiveHalf at hp
          exact hp
        exact False.elim (not_lt_of_ge hnonpos hpositive)
    · intro h
      exact ⟨Or.inl h, h.2⟩
  rw [hnum, show sourceSphere3LongitudeWeightedBandAt n = A ∪ B by rfl,
    measure_union hAB hmeasB,
    sourceSphere3LatitudeBandAt_nonpos_measure_eq_positive]
  simp only [A, B, sourceSphere3LatitudeBandMass, sourceSphere3Measure]
  rw [ENNReal.toReal_add (ne_of_lt (measure_lt_top _ _))
    (ne_of_lt (measure_lt_top _ _))]
  have hAeq : sourceSphere3Measure A * 2 = sourceSphere3LatitudeBandMass n := by
    calc
      sourceSphere3Measure A * 2 =
          2 * sourceSphere3Measure A := by rw [mul_comm]
      _ = sourceSphere3LatitudeBandMass n := by
        simpa [A, sourceSphere3LatitudeBandMass, sourceSphere3Measure,
          sourceSphere3LatitudeBandAt] using
          (sourceSphere3_latitudeBand_measure_eq_two_mul_positiveHalf
            (sourceSphere3LatitudeRadius n)).symm
  have hBeq : sourceSphere3Measure
      (sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ∩
        sourceSphere3PositiveHalf) * 2 =
      sourceSphere3LatitudeBandMass (sourceSphere3NarrowIndex n) := by
    calc
      sourceSphere3Measure
          (sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ∩
            sourceSphere3PositiveHalf) * 2 =
          2 * sourceSphere3Measure
            (sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ∩
              sourceSphere3PositiveHalf) := by rw [mul_comm]
      _ = sourceSphere3LatitudeBandMass (sourceSphere3NarrowIndex n) := by
        simpa [sourceSphere3LatitudeBandMass, sourceSphere3Measure,
          sourceSphere3LatitudeBandAt] using
          (sourceSphere3_latitudeBand_measure_eq_two_mul_positiveHalf
            (sourceSphere3LatitudeRadius (sourceSphere3NarrowIndex n))).symm
  have hAreal := congrArg ENNReal.toReal hAeq
  have hBreal := congrArg ENNReal.toReal hBeq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hAreal hBreal
  have hAreal' : (sourceSphere3Measure A).toReal =
      (sourceSphere3LatitudeBandMass n).toReal / 2 := by nlinarith
  have hBreal' :
      (sourceSphere3Measure
        (sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ∩
          sourceSphere3PositiveHalf)).toReal =
      (sourceSphere3LatitudeBandMass (sourceSphere3NarrowIndex n)).toReal / 2 := by
    nlinarith
  change (sourceSphere3Measure A).toReal /
      ((sourceSphere3Measure A).toReal +
        (sourceSphere3Measure
          (sourceSphere3LatitudeBandAt (sourceSphere3NarrowIndex n) ∩
            sourceSphere3PositiveHalf)).toReal) = _
  rw [hAreal', hBreal']
  field_simp
  <;> ring_nf
  <;> simp only [sourceSphere3LatitudeBandMass, sourceSphere3Measure]

theorem sourceSphere3LongitudeWeightedBandAt_conditional_ratio_tendsto_one :
    Tendsto (fun n : ℕ =>
      (sourceSphere3Measure
        (sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n)).toReal)
      atTop (𝓝 1) := by
  have hratio (n : ℕ) := sourceSphere3LongitudeWeightedBandAt_conditional_ratio n
  have hgap : ∀ n : ℕ, 0 ≤ 1 -
      (sourceSphere3Measure
        (sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n)).toReal ∧
      1 -
        (sourceSphere3Measure
          (sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
          (sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n)).toReal ≤
        1 / ((n : ℝ) + 1) := by
    intro n
    rw [hratio n]
    let M := (sourceSphere3LatitudeBandMass n).toReal
    let N := (sourceSphere3LatitudeBandMass (sourceSphere3NarrowIndex n)).toReal
    have hMpos : 0 < M := by
      dsimp [M]
      exact ENNReal.toReal_pos
        (ne_of_gt (sourceSphere3LatitudeBandAt_mass_pos n))
        (sourceSphere3LatitudeBandAt_mass_ne_top n)
    have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
    have hsum : 0 < M + N := by dsimp [M, N]; positivity
    have hboundR : N < M / ((n : ℝ) + 1) := by
      exact sourceSphere3NarrowIndex_spec n |>.2
    have hgapEq : 1 - M / (M + N) = N / (M + N) := by
      field_simp [ne_of_gt hsum]
      <;> ring
    constructor
    · rw [hgapEq]
      exact div_nonneg hNnonneg hsum.le
    · rw [hgapEq]
      apply (div_le_div_iff₀ hsum (by positivity : 0 < (n : ℝ) + 1)).2
      have hprod : N * ((n : ℝ) + 1) < M :=
        (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hboundR
      exact le_of_lt (by nlinarith)
  have hbound : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hgapLim : Tendsto (fun n : ℕ => 1 -
      (sourceSphere3Measure
        (sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n)).toReal)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hgap n).1) (fun n => (hgap n).2)
    exact hbound
  have hEq : (fun n : ℕ =>
      (sourceSphere3Measure
        (sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n)).toReal) =
      fun n => 1 - (1 -
        (sourceSphere3Measure
          (sourceSphere3LongitudeWeightedBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (sourceSphere3Measure (sourceSphere3LongitudeWeightedBandAt n)).toReal) := by
    funext n
    ring
  rw [hEq]
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using hconst.sub hgapLim

end ProSto.Conditioning
