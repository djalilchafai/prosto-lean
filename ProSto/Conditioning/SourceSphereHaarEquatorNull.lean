import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A source-facing geometric fact for `ch-conditionnement.tex:claim-991-161`:
with Mathlib's `Measure.toSphere` surface measure in three-dimensional Euclidean
space, the equator is null. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace ProSto.Conditioning

theorem euclideanSphere_coordinateEquator_toSphere_null
    {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    ((volume : Measure (EuclideanSpace ℝ ι)).toSphere)
      {x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 | x.1.ofLp i = 0} = 0 := by
  let E := EuclideanSpace ℝ ι
  have hs : MeasurableSet {x : Metric.sphere (0 : E) 1 | x.1.ofLp i = 0} :=
    (isClosed_eq ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)) |>.comp
      continuous_subtypeVal) continuous_const).measurableSet
  rw [Measure.toSphere_apply' (μ := (volume : Measure E)) hs]
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val ''
      {x : Metric.sphere (0 : E) 1 | x.1.ofLp i = 0}) ⊆
      {x : E | x.ofLp i = 0} := by
    rintro x ⟨r, hr, y, hy, rfl⟩
    rcases hy with ⟨z, hz, hzy⟩
    have hcoord : y.ofLp i = 0 := by rw [← hzy]; exact hz
    change r * y.ofLp i = 0
    rw [hcoord]
    ring
  have hzeroPi : (volume : Measure (ι → ℝ)) {x : ι → ℝ | x i = 0} = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i 0
  have hzero : (volume : Measure E) {x : E | x.ofLp i = 0} = 0 := by
    let e := PiLp.volume_preserving_ofLp (ι := ι)
    have hsPi : MeasurableSet {y : ι → ℝ | y i = 0} :=
      (isClosed_eq (continuous_apply i) continuous_const).measurableSet
    calc
      (volume : Measure E) {x : E | x.ofLp i = 0} =
          (volume : Measure E) ((WithLp.ofLp : E → (ι → ℝ)) ⁻¹' {y | y i = 0}) := by rfl
      _ = (Measure.map (WithLp.ofLp : E → (ι → ℝ)) volume) {y | y i = 0} :=
        (Measure.map_apply (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).measurable hsPi).symm
      _ = (volume : Measure (ι → ℝ)) {y | y i = 0} := by rw [e.map_eq]
      _ = 0 := hzeroPi
  have hcone_null : (volume : Measure E)
      (Ioo (0 : ℝ) 1 • (Subtype.val ''
        {x : Metric.sphere (0 : E) 1 | x.1.ofLp i = 0})) = 0 :=
    measure_mono_null hcone hzero
  rw [hcone_null]
  simp

noncomputable def sourceSphereAntipode (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨-x.1, by simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using x.2⟩

theorem sourceSphereAntipode_involutive : Function.Involutive sourceSphereAntipode := by
  intro x
  apply Subtype.ext
  simp [sourceSphereAntipode]

theorem sourceSphere_toSphere_antipode_preimage_eq
    (s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ) (hs : IsOpen s) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      (sourceSphereAntipode ⁻¹' s) =
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) s := by
  let E := EuclideanSpace ℝ (Fin 3)
  let C : Set E := Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have hsa : IsOpen (sourceSphereAntipode ⁻¹' s) := hs.preimage (by
    fun_prop [sourceSphereAntipode])
  have hconeOpen : IsOpen C := by
    dsimp [C]
    exact isOpen_Ioo.smul_sphere one_ne_zero (by simp) hs
  have hconeAntiOpen : IsOpen (Ioo (0 : ℝ) 1 •
      (Subtype.val '' (sourceSphereAntipode ⁻¹' s))) := by
    exact isOpen_Ioo.smul_sphere one_ne_zero (by simp) hsa
  have hcone : Ioo (0 : ℝ) 1 •
      (Subtype.val '' (sourceSphereAntipode ⁻¹' s)) = -C := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨p, hp, hpy⟩, rfl⟩
      refine ⟨r, hr, (sourceSphereAntipode p).1, ?_, ?_⟩
      · exact ⟨sourceSphereAntipode p, hp, rfl⟩
      · rw [← hpy]
        simp [C, sourceSphereAntipode, smul_neg]
    · rintro ⟨r, hr, y, ⟨p, hp, rfl⟩, hxy⟩
      have ha : sourceSphereAntipode (sourceSphereAntipode p) ∈ s := by
        rw [sourceSphereAntipode_involutive p]
        exact hp
      refine ⟨r, hr, (sourceSphereAntipode p).1, ?_, ?_⟩
      · exact ⟨sourceSphereAntipode p, ha, rfl⟩
      · calc
          r • (sourceSphereAntipode p).1 = -(r • p.1) := by
            simp [sourceSphereAntipode, smul_neg]
          _ = x := by
            have hneg : -(r • p.1) = -(-x) := congrArg Neg.neg hxy
            rw [hneg, neg_neg]
  have hneg : MeasurePreserving (fun x : E => -x) (volume : Measure E) volume := by
    exact LinearIsometryEquiv.measurePreserving ((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E))
  have hnegPre : (fun x : E => -x) ⁻¹' C = -C := by
    ext x
    simp [C, Set.mem_neg]
  have hmeasure : (volume : Measure E) (-C) = (volume : Measure E) C := by
    rw [← hnegPre]
    exact hneg.measure_preimage hconeOpen.measurableSet.nullMeasurableSet
  rw [Measure.toSphere_apply' (μ := (volume : Measure E)) hsa.measurableSet,
    Measure.toSphere_apply' (μ := (volume : Measure E)) hs.measurableSet,
    hcone, hmeasure]

abbrev SourceSphere3 := EuclideanSpace ℝ (Fin 3)

noncomputable def sourceSphere3Equator : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  {x | x.1.ofLp 2 = 0}

theorem sourceSphere3Equator_measurable :
    MeasurableSet sourceSphere3Equator := by
  exact (isClosed_eq ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)) |>.comp continuous_subtypeVal) continuous_const).measurableSet

theorem sourceSphere3_equator_has_zero_toSphere_measure :
    ((volume : Measure SourceSphere3).toSphere) sourceSphere3Equator = 0 := by
  simpa [sourceSphere3Equator, SourceSphere3] using
    (euclideanSphere_coordinateEquator_toSphere_null (ι := Fin 3) 2)


def sourceSphere3LatitudeBand (ε : ℝ) : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  {x | |x.1.ofLp 2| < ε}

theorem sourceSphere3LatitudeBand_isOpen (ε : ℝ) :
    IsOpen (sourceSphere3LatitudeBand ε) := by
  change IsOpen ((fun x : Metric.sphere (0 : SourceSphere3) 1 => |x.1.ofLp 2|) ⁻¹' Iio ε)
  have ho : IsOpen (Iio ε : Set ℝ) := isOpen_Iio
  exact IsOpen.preimage
    (continuous_abs.comp ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)) |>.comp continuous_subtypeVal)) ho

theorem sourceSphere3LatitudeBand_nonempty (ε : ℝ) (hε : 0 < ε) :
    (sourceSphere3LatitudeBand ε).Nonempty := by
  let x : SourceSphere3 := EuclideanSpace.single 0 1
  have hxnorm : ‖x‖ = 1 := by simp [x]
  let p : Metric.sphere (0 : SourceSphere3) 1 := ⟨x, by
    simpa [Metric.mem_sphere, dist_zero_right] using hxnorm⟩
  refine ⟨p, ?_⟩
  simp [sourceSphere3LatitudeBand, p, x, hε]

theorem sourceSphere3LatitudeBand_has_positive_toSphere_measure
    (ε : ℝ) (hε : 0 < ε) :
    0 < ((volume : Measure SourceSphere3).toSphere) (sourceSphere3LatitudeBand ε) := by
  exact pos_iff_ne_zero.mpr <| Measure.IsOpenPosMeasure.open_pos _
    (sourceSphere3LatitudeBand_isOpen ε)
    (sourceSphere3LatitudeBand_nonempty ε hε)


def sourceSphere3PositiveHalf : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  {x | 0 < x.1.ofLp 0}

def sourceSphere3NegativeHalf : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  {x | x.1.ofLp 0 < 0}

private theorem sourceSphere3PositiveHalf_isOpen : IsOpen sourceSphere3PositiveHalf := by
  change IsOpen ((fun x : Metric.sphere (0 : SourceSphere3) 1 => x.1.ofLp 0) ⁻¹' Ioi 0)
  exact isOpen_Ioi.preimage
    ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
      continuous_subtypeVal))

def sourceSphere3ZeroMeridian : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  {x | x.1.ofLp 0 = 0}

theorem sourceSphere3_antipode_latitude_halves_equal (ε : ℝ) :
    ((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf) =
    ((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3NegativeHalf) := by
  have hcoord : Continuous (fun x : Metric.sphere (0 : SourceSphere3) 1 => x.1.ofLp 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtypeVal)
  have hs : IsOpen (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf) :=
    (sourceSphere3LatitudeBand_isOpen ε).inter sourceSphere3PositiveHalf_isOpen
  have hpre : sourceSphereAntipode ⁻¹'
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf) =
      sourceSphere3LatitudeBand ε ∩ sourceSphere3NegativeHalf := by
    ext x
    simp [sourceSphereAntipode, sourceSphere3LatitudeBand,
      sourceSphere3PositiveHalf, sourceSphere3NegativeHalf, abs_neg]
  rw [← hpre]
  exact (sourceSphere_toSphere_antipode_preimage_eq _ hs).symm

theorem sourceSphere3_zeroMeridian_has_zero_measure :
    ((volume : Measure SourceSphere3).toSphere) sourceSphere3ZeroMeridian = 0 := by
  simpa [sourceSphere3ZeroMeridian, SourceSphere3] using
    (euclideanSphere_coordinateEquator_toSphere_null (ι := Fin 3) 0)

theorem sourceSphere3_latitudeBand_decomposition (ε : ℝ) :
    sourceSphere3LatitudeBand ε =
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf) ∪
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3NegativeHalf) ∪
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3ZeroMeridian) := by
  ext x
  change (|x.1.ofLp 2| < ε) ↔
    (((|x.1.ofLp 2| < ε ∧ 0 < x.1.ofLp 0) ∨
      (|x.1.ofLp 2| < ε ∧ x.1.ofLp 0 < 0)) ∨
        (|x.1.ofLp 2| < ε ∧ x.1.ofLp 0 = 0))
  constructor
  · intro hx
    by_cases hp : 0 < x.1.ofLp 0
    · exact Or.inl (Or.inl ⟨hx, hp⟩)
    · by_cases hn : x.1.ofLp 0 < 0
      · exact Or.inl (Or.inr ⟨hx, hn⟩)
      · exact Or.inr ⟨hx, le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

theorem sourceSphere3_latitudeBand_measure_eq_two_mul_positiveHalf (ε : ℝ) :
    ((volume : Measure SourceSphere3).toSphere) (sourceSphere3LatitudeBand ε) =
      2 * ((volume : Measure SourceSphere3).toSphere
        (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf)) := by
  let μ : Measure (Metric.sphere (0 : SourceSphere3) 1) :=
    (volume : Measure SourceSphere3).toSphere
  let A := sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf
  let B := sourceSphere3LatitudeBand ε ∩ sourceSphere3NegativeHalf
  let Z := sourceSphere3LatitudeBand ε ∩ sourceSphere3ZeroMeridian
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hp : 0 < x.1.ofLp 0 := hxA.2
    have hn : x.1.ofLp 0 < 0 := hxB.2
    linarith
  have hdisjUnionZ : Disjoint (A ∪ B) Z := by
    rw [Set.disjoint_left]
    intro x hx hxZ
    change x ∈ (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf) ∨
      x ∈ (sourceSphere3LatitudeBand ε ∩ sourceSphere3NegativeHalf) at hx
    change x ∈ (sourceSphere3LatitudeBand ε ∩ sourceSphere3ZeroMeridian) at hxZ
    have hz := hxZ.2
    change x.1.ofLp 0 = 0 at hz
    rcases hx with hxA | hxB
    · have hp := hxA.2
      change 0 < x.1.ofLp 0 at hp
      linarith
    · have hn := hxB.2
      change x.1.ofLp 0 < 0 at hn
      linarith
  have hcoord : Continuous (fun x : Metric.sphere (0 : SourceSphere3) 1 => x.1.ofLp 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtypeVal)
  have hposOpen : IsOpen sourceSphere3PositiveHalf := sourceSphere3PositiveHalf_isOpen
  have hnegOpen : IsOpen sourceSphere3NegativeHalf := isOpen_Iio.preimage hcoord
  have hmeasA : MeasurableSet A :=
    ((sourceSphere3LatitudeBand_isOpen ε).inter hposOpen).measurableSet
  have hmeasB : MeasurableSet B := ((sourceSphere3LatitudeBand_isOpen ε).inter hnegOpen).measurableSet
  have hmeasZ : MeasurableSet Z := by
    exact (sourceSphere3LatitudeBand_isOpen ε).measurableSet.inter
      (isClosed_eq ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)) |>.comp
        continuous_subtypeVal) continuous_const).measurableSet
  have hdecomp := sourceSphere3_latitudeBand_decomposition ε
  have hsymm : μ A = μ B := by
    exact sourceSphere3_antipode_latitude_halves_equal ε
  have hzero : μ Z = 0 := by
    exact measure_mono_null (by
      intro x hx
      exact hx.2) sourceSphere3_zeroMeridian_has_zero_measure
  calc
    μ (sourceSphere3LatitudeBand ε) = μ (A ∪ B ∪ Z) := by rw [hdecomp]
    _ = μ (A ∪ B) + μ Z := measure_union hdisjUnionZ hmeasZ
    _ = μ A + μ B + μ Z := by rw [measure_union hdisjAB hmeasB]
    _ = 2 * μ A := by rw [hzero, add_zero, hsymm]; norm_num [two_mul]

theorem sourceSphere3_latitudeBand_conditional_half (ε : ℝ) (hε : 0 < ε) :
    (((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf)).toReal /
      (((volume : Measure SourceSphere3).toSphere) (sourceSphere3LatitudeBand ε)).toReal =
        1 / 2 := by
  let μ : Measure (Metric.sphere (0 : SourceSphere3) 1) :=
    (volume : Measure SourceSphere3).toSphere
  have hratio := sourceSphere3_latitudeBand_measure_eq_two_mul_positiveHalf ε
  have hreal : (μ (sourceSphere3LatitudeBand ε)).toReal =
      2 * (μ (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf)).toReal := by
    have h := congrArg ENNReal.toReal hratio
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, μ] using h
  have hpos : 0 < (μ (sourceSphere3LatitudeBand ε)).toReal :=
    ENNReal.toReal_pos (ne_of_gt
      (sourceSphere3LatitudeBand_has_positive_toSphere_measure ε hε))
      (ne_of_lt (measure_lt_top μ (sourceSphere3LatitudeBand ε)))
  change (μ (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf)).toReal /
      (μ (sourceSphere3LatitudeBand ε)).toReal = 1 / 2
  have hApos : 0 < (μ (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf)).toReal := by
    nlinarith
  rw [hreal]
  field_simp [ne_of_gt hApos]


noncomputable def sourceSphere3LatitudeRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

noncomputable def sourceSphere3LatitudeBandAt (n : ℕ) : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n)

theorem sourceSphere3LatitudeRadius_tendsto_zero :
    Tendsto sourceSphere3LatitudeRadius atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    apply Filter.tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall fun n => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  unfold sourceSphere3LatitudeRadius
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

theorem sourceSphere3LatitudeBandAt_has_positive_measure (n : ℕ) :
    0 < ((volume : Measure SourceSphere3).toSphere) (sourceSphere3LatitudeBandAt n) := by
  apply sourceSphere3LatitudeBand_has_positive_toSphere_measure
  dsimp [sourceSphere3LatitudeRadius]
  positivity

noncomputable def sourceSphere3LongitudeDependentBandAt (n : ℕ) : Set (Metric.sphere (0 : SourceSphere3) 1) :=
  (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf) ∪
    (sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ∩
      sourceSphere3NegativeHalf)

theorem sourceSphere3LongitudeDependentBandAt_isOpen (n : ℕ) :
    IsOpen (sourceSphere3LongitudeDependentBandAt n) := by
  have hcoord : Continuous (fun x : Metric.sphere (0 : SourceSphere3) 1 => x.1.ofLp 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtypeVal)
  have hpos : IsOpen sourceSphere3PositiveHalf := sourceSphere3PositiveHalf_isOpen
  have hneg : IsOpen sourceSphere3NegativeHalf := isOpen_Iio.preimage hcoord
  exact ((sourceSphere3LatitudeBand_isOpen _).inter hpos).union
    ((sourceSphere3LatitudeBand_isOpen _).inter hneg)

theorem sourceSphere3LongitudeDependentBandAt_nonempty (n : ℕ) :
    (sourceSphere3LongitudeDependentBandAt n).Nonempty := by
  let x : SourceSphere3 := EuclideanSpace.single 0 1
  have hxnorm : ‖x‖ = 1 := by simp [x]
  let p : Metric.sphere (0 : SourceSphere3) 1 := ⟨x, by
    simpa [Metric.mem_sphere, dist_zero_right] using hxnorm⟩
  refine ⟨p, ?_⟩
  left
  simp [sourceSphere3LatitudeBandAt, sourceSphere3LatitudeBand,
    sourceSphere3PositiveHalf, p, x, sourceSphere3LatitudeRadius] <;> positivity

theorem sourceSphere3LongitudeDependentBandAt_has_positive_measure (n : ℕ) :
    0 < ((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LongitudeDependentBandAt n) := by
  exact pos_iff_ne_zero.mpr <| Measure.IsOpenPosMeasure.open_pos _
    (sourceSphere3LongitudeDependentBandAt_isOpen n)
    (sourceSphere3LongitudeDependentBandAt_nonempty n)

theorem sourceSphere3LongitudeDependentBandAt_shrinks_to_equator (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      sourceSphere3LongitudeDependentBandAt n ⊆ {x : Metric.sphere (0 : SourceSphere3) 1 |
        |x.1.ofLp 2| < ε} := by
  have hsmall : ∀ᶠ n : ℕ in atTop, sourceSphere3LatitudeRadius n < ε :=
    sourceSphere3LatitudeRadius_tendsto_zero.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  intro x hx
  rcases hx with hx | hx
  · have hxband := hx.1
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n at hxband
    exact lt_trans hxband hn
  · have hhalf : sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ⊆
        sourceSphere3LatitudeBandAt n := by
      intro y hy
      change |y.1.ofLp 2| < sourceSphere3LatitudeRadius n / 2 at hy
      change |y.1.ofLp 2| < sourceSphere3LatitudeRadius n
      have hr : 0 < sourceSphere3LatitudeRadius n := by
        dsimp [sourceSphere3LatitudeRadius]
        positivity
      nlinarith
    have hy : x ∈ sourceSphere3LatitudeBandAt n := hhalf hx.1
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n at hy
    exact lt_trans hy hn

theorem sourceSphere3LongitudeDependentBandAt_measure_eq_sum (n : ℕ) :
    ((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LongitudeDependentBandAt n) =
      ((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf) +
      ((volume : Measure SourceSphere3).toSphere
        (sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ∩
          sourceSphere3PositiveHalf)) := by
  let A := sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf
  let B := sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ∩
    sourceSphere3NegativeHalf
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hp := hxA.2
    have hn := hxB.2
    change 0 < x.1.ofLp 0 at hp
    change x.1.ofLp 0 < 0 at hn
    linarith
  have hmeasB : MeasurableSet B :=
    ((sourceSphere3LatitudeBand_isOpen _).inter
      (isOpen_Iio.preimage ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtypeVal)))).measurableSet
  have hsymm := sourceSphere3_antipode_latitude_halves_equal
    (sourceSphere3LatitudeRadius n / 2)
  calc
    ((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LongitudeDependentBandAt n) =
      ((volume : Measure SourceSphere3).toSphere) A +
        ((volume : Measure SourceSphere3).toSphere) B := by
          exact measure_union hdisj hmeasB
    _ = ((volume : Measure SourceSphere3).toSphere)
          (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf) +
        ((volume : Measure SourceSphere3).toSphere)
          (sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ∩
            sourceSphere3PositiveHalf) := by
          rw [show A = sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf by rfl,
            show B = sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ∩
              sourceSphere3NegativeHalf by rfl]
          exact congrArg (fun t =>
            ((volume : Measure SourceSphere3).toSphere)
              (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf) + t) hsymm.symm

theorem sourceSphere3LongitudeDependentBandAt_positiveHalf_eq (n : ℕ) :
    sourceSphere3LongitudeDependentBandAt n ∩ sourceSphere3PositiveHalf =
      sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf := by
  let A := sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf
  let B := sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ∩
    sourceSphere3NegativeHalf
  have hdisj : Disjoint B sourceSphere3PositiveHalf := by
    rw [Set.disjoint_left]
    intro x hxB hxP
    have hn := hxB.2
    have hp := hxP
    change x.1.ofLp 0 < 0 at hn
    change 0 < x.1.ofLp 0 at hp
    linarith
  change (A ∪ B) ∩ sourceSphere3PositiveHalf = A
  ext x
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨hxA | hxB, hxP⟩
    · exact hxA
    · exact False.elim ((Set.disjoint_left.mp hdisj hxB) hxP)
  · intro hxA
    exact ⟨Or.inl hxA, hxA.2⟩

theorem sourceSphere3LongitudeDependentBandAt_conditional_ratio_eq (n : ℕ) :
    (((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LongitudeDependentBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
      (((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LongitudeDependentBandAt n)).toReal =
    (((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
      ((((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf)).toReal +
       (((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LatitudeBand (sourceSphere3LatitudeRadius n / 2) ∩
          sourceSphere3PositiveHalf)).toReal) := by
  rw [show sourceSphere3LongitudeDependentBandAt n ∩ sourceSphere3PositiveHalf =
      sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf by
        exact sourceSphere3LongitudeDependentBandAt_positiveHalf_eq n,
    sourceSphere3LongitudeDependentBandAt_measure_eq_sum n,
    ENNReal.toReal_add (ne_of_lt (measure_lt_top _ _))
      (ne_of_lt (measure_lt_top _ _))]

theorem sourceSphere3_latitudePositiveHalf_has_positive_measure (ε : ℝ)
    (hε : 0 < ε) :
    0 < ((volume : Measure SourceSphere3).toSphere)
      (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf) := by
  let x : SourceSphere3 := EuclideanSpace.single 0 1
  have hxnorm : ‖x‖ = 1 := by simp [x]
  let p : Metric.sphere (0 : SourceSphere3) 1 := ⟨x, by
    simpa [Metric.mem_sphere, dist_zero_right] using hxnorm⟩
  have hp : p ∈ sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf := by
    simp [sourceSphere3LatitudeBand, sourceSphere3PositiveHalf, p, x, hε]
  have hopen : IsOpen (sourceSphere3LatitudeBand ε ∩ sourceSphere3PositiveHalf) := by
    exact (sourceSphere3LatitudeBand_isOpen ε).inter sourceSphere3PositiveHalf_isOpen
  exact pos_iff_ne_zero.mpr <| Measure.IsOpenPosMeasure.open_pos _ hopen ⟨p, hp⟩

theorem sourceSphere3LongitudeDependentBandAt_conditional_ratio_bounds (n : ℕ) :
    (1 / 2 : ℝ) ≤
      (((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LongitudeDependentBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (((volume : Measure SourceSphere3).toSphere)
          (sourceSphere3LongitudeDependentBandAt n)).toReal ∧
    (((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LongitudeDependentBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (((volume : Measure SourceSphere3).toSphere)
          (sourceSphere3LongitudeDependentBandAt n)).toReal < 1 := by
  let μ : Measure (Metric.sphere (0 : SourceSphere3) 1) :=
    (volume : Measure SourceSphere3).toSphere
  let A := μ (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf)
  let B := μ (sourceSphere3LatitudeBand
    (sourceSphere3LatitudeRadius n / 2) ∩ sourceSphere3PositiveHalf)
  have hrad : 0 < sourceSphere3LatitudeRadius n := by
    dsimp [sourceSphere3LatitudeRadius]
    positivity
  have hA : 0 < A := by
    dsimp [A, μ, sourceSphere3LatitudeBandAt]
    exact sourceSphere3_latitudePositiveHalf_has_positive_measure _ hrad
  have hB : 0 < B := by
    dsimp [B, μ]
    exact sourceSphere3_latitudePositiveHalf_has_positive_measure _ (by linarith)
  have hsubset : sourceSphere3LatitudeBand
      (sourceSphere3LatitudeRadius n / 2) ∩ sourceSphere3PositiveHalf ⊆
      sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf := by
    intro x hx
    rcases hx with ⟨hxband, hxhalf⟩
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n / 2 at hxband
    refine ⟨?_, hxhalf⟩
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n
    linarith
  have hBA : B ≤ A := measure_mono hsubset
  have hAne : A ≠ ⊤ := ne_of_lt (measure_lt_top μ _)
  have hBne : B ≠ ⊤ := ne_of_lt (measure_lt_top μ _)
  have hAreal : 0 < A.toReal := ENNReal.toReal_pos (ne_of_gt hA) hAne
  have hBreal : 0 < B.toReal := ENNReal.toReal_pos (ne_of_gt hB) hBne
  have hBle : B.toReal ≤ A.toReal := ENNReal.toReal_mono hAne hBA
  rw [sourceSphere3LongitudeDependentBandAt_conditional_ratio_eq]
  change (1 / 2 : ℝ) ≤ A.toReal / (A.toReal + B.toReal) ∧
    A.toReal / (A.toReal + B.toReal) < 1
  have hsum : 0 < A.toReal + B.toReal := by linarith
  constructor
  · apply (le_div_iff₀ hsum).2
    nlinarith
  · rw [div_lt_one hsum]
    linarith

theorem sourceSphere3_latitudeBandAt_conditional_ratio_tendsto_half :
    Tendsto (fun n : ℕ =>
      (((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (((volume : Measure SourceSphere3).toSphere)
          (sourceSphere3LatitudeBandAt n)).toReal) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hratio (n : ℕ) :
      (((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (((volume : Measure SourceSphere3).toSphere)
          (sourceSphere3LatitudeBandAt n)).toReal = 1 / 2 := by
    apply sourceSphere3_latitudeBand_conditional_half
    dsimp [sourceSphere3LatitudeBandAt, sourceSphere3LatitudeRadius]
    positivity
  have hfun : (fun n : ℕ =>
      (((volume : Measure SourceSphere3).toSphere)
        (sourceSphere3LatitudeBandAt n ∩ sourceSphere3PositiveHalf)).toReal /
        (((volume : Measure SourceSphere3).toSphere)
          (sourceSphere3LatitudeBandAt n)).toReal) = fun _ => (1 / 2 : ℝ) :=
    funext hratio
  rw [hfun]
  exact tendsto_const_nhds

theorem sourceSphere3LatitudeBandAt_shrinks_to_equator (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      sourceSphere3LatitudeBandAt n ⊆ {x : Metric.sphere (0 : SourceSphere3) 1 |
        |x.1.ofLp 2| < ε} := by
  have hsmall : ∀ᶠ n : ℕ in atTop, sourceSphere3LatitudeRadius n < ε :=
    sourceSphere3LatitudeRadius_tendsto_zero.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  intro x hx
  exact lt_trans hx hn

end ProSto.Conditioning
