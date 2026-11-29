import ProSto.Conditioning.SourceSphereConditioningConstructionDependence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Source-facing exact coordinate neighborhoods and the normalized uniform
law for the Borel--Kolmogorov sphere remark (`ch-conditionnement.tex:997-999`).
The longitude phrase is ambiguous about whether it is meant to approach the
same great circle as the latitude family; the concrete coordinate families
here approach the equator and a meridian, respectively. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace ProSto.Conditioning

abbrev sourceSphere3NullType := Metric.sphere (0 : SourceSphere3) 1

instance : Nonempty sourceSphere3NullType := by
  let v : SourceSphere3 := EuclideanSpace.single 2 1
  have hv : ‖v‖ = 1 := by simp [v]
  exact ⟨⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩⟩

noncomputable abbrev sourceSphere3HaarMeasure : Measure sourceSphere3NullType :=
  (volume : Measure SourceSphere3).toSphere

noncomputable def sourceSphere3HaarFinite : FiniteMeasure sourceSphere3NullType :=
  ⟨sourceSphere3HaarMeasure, inferInstance⟩

noncomputable def sourceSphere3UniformProbability : ProbabilityMeasure sourceSphere3NullType :=
  sourceSphere3HaarFinite.normalize

noncomputable abbrev sourceSphere3UniformMeasure : Measure sourceSphere3NullType :=
  sourceSphere3UniformProbability

private def sourceSphere3Swap01 (x : SourceSphere3) : SourceSphere3 :=
  WithLp.toLp 2 (fun i : Fin 3 => x.ofLp (Equiv.swap 0 1 i))

private theorem sourceSphere3Swap01_involutive (x : SourceSphere3) :
    sourceSphere3Swap01 (sourceSphere3Swap01 x) = x := by
  ext i
  simp [sourceSphere3Swap01]

private def sourceSphere3Swap01Linear : SourceSphere3 →ₗ[ℝ] SourceSphere3 where
  toFun := sourceSphere3Swap01
  map_add' x y := by
    ext i
    simp [sourceSphere3Swap01]
  map_smul' c x := by
    ext i
    simp [sourceSphere3Swap01]

private def sourceSphere3Swap01Isometry : SourceSphere3 →ₗᵢ[ℝ] SourceSphere3 where
  toLinearMap := sourceSphere3Swap01Linear
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Equiv.sum_comp (Equiv.swap 0 1) (fun i : Fin 3 => ‖x.ofLp i‖ ^ 2)

private noncomputable def sourceSphere3Swap01Equiv : SourceSphere3 ≃ₗᵢ[ℝ] SourceSphere3 :=
  LinearIsometryEquiv.ofSurjective sourceSphere3Swap01Isometry (by
    intro y
    exact ⟨sourceSphere3Swap01 y, sourceSphere3Swap01_involutive y⟩)

private theorem sourceSphere3Swap01Equiv_apply (x : SourceSphere3) :
    sourceSphere3Swap01Equiv x = sourceSphere3Swap01 x := rfl

private noncomputable def sourceSphere3Swap01Sphere (x : sourceSphere3NullType) : sourceSphere3NullType :=
  ⟨sourceSphere3Swap01 x.1, by
    have hxnorm : ‖x.1‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using x.2
    have hyNorm : ‖sourceSphere3Swap01 x.1‖ = 1 := by
      calc
        ‖sourceSphere3Swap01 x.1‖ =
            ‖sourceSphere3Swap01Isometry.toLinearMap x.1‖ := rfl
        _ = ‖x.1‖ := sourceSphere3Swap01Isometry.norm_map' x.1
        _ = 1 := hxnorm
    simpa [Metric.mem_sphere, dist_zero_right] using hyNorm⟩

private theorem sourceSphere3Swap01Sphere_involutive (x : sourceSphere3NullType) :
    sourceSphere3Swap01Sphere (sourceSphere3Swap01Sphere x) = x := by
  apply Subtype.ext
  change sourceSphere3Swap01 (sourceSphere3Swap01 x.1) = x.1
  exact sourceSphere3Swap01_involutive x.1

private theorem sourceSphere3Swap01_cone_preimage (s : Set sourceSphere3NullType) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sourceSphere3Swap01Sphere ⁻¹' s)) =
      sourceSphere3Swap01Equiv ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨r, hr, (sourceSphere3Swap01Sphere p).1, ⟨sourceSphere3Swap01Sphere p, hp, rfl⟩, ?_⟩
    simp [sourceSphere3Swap01Sphere, sourceSphere3Swap01Equiv_apply, map_smul]
  · rintro ⟨r, hr, y, ⟨p, hp, rfl⟩, hxy⟩
    refine ⟨r, hr, (sourceSphere3Swap01Sphere p).1,
      ⟨sourceSphere3Swap01Sphere p, ?_, rfl⟩, ?_⟩
    · simpa [sourceSphere3Swap01Sphere_involutive] using hp
    · have hcomp (z : SourceSphere3) : sourceSphere3Swap01Equiv
          (sourceSphere3Swap01Equiv z) = z := by
        change sourceSphere3Swap01 (sourceSphere3Swap01 z) = z
        exact sourceSphere3Swap01_involutive z
      have h := congrArg sourceSphere3Swap01Equiv hxy
      rw [hcomp] at h
      simpa [sourceSphere3Swap01Sphere, sourceSphere3Swap01Equiv_apply, map_smul] using h

private theorem sourceSphere3Swap01Sphere_toSphere_preimage_eq
    (s : Set sourceSphere3NullType) (hs : IsOpen s) :
    sourceSphere3HaarMeasure (sourceSphere3Swap01Sphere ⁻¹' s) =
      sourceSphere3HaarMeasure s := by
  have hpre : IsOpen (sourceSphere3Swap01Sphere ⁻¹' s) :=
    hs.preimage (by
      exact (sourceSphere3Swap01Isometry.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => (sourceSphere3Swap01Sphere x).2))
  have hcone : IsOpen (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) :=
    isOpen_Ioo.smul_sphere one_ne_zero (by simp) hs
  rw [Measure.toSphere_apply' (μ := (volume : Measure SourceSphere3)) hpre.measurableSet,
    Measure.toSphere_apply' (μ := (volume : Measure SourceSphere3)) hs.measurableSet,
    sourceSphere3Swap01_cone_preimage]
  apply congrArg (fun m : ℝ≥0∞ =>
    (Module.finrank ℝ SourceSphere3 : ℝ≥0∞) * m)
  exact sourceSphere3Swap01Equiv.measurePreserving.measure_preimage
    hcone.measurableSet.nullMeasurableSet

private theorem sourceSphere3Swap01Sphere_measurePreserving :
    MeasurePreserving sourceSphere3Swap01Sphere sourceSphere3HaarMeasure
      sourceSphere3HaarMeasure := by
  have hf : Measurable sourceSphere3Swap01Sphere := by
    exact ((sourceSphere3Swap01Isometry.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => (sourceSphere3Swap01Sphere x).2)).measurable
  refine ⟨hf, ?_⟩
  have hgen : (inferInstance : MeasurableSpace sourceSphere3NullType) =
      MeasurableSpace.generateFrom {s | IsOpen s} := by
    rw [BorelSpace.measurable_eq (α := sourceSphere3NullType), borel]
  apply MeasureTheory.ext_of_generate_finite {s | IsOpen s} hgen isPiSystem_isOpen
  · intro s hs
    change IsOpen s at hs
    rw [Measure.map_apply hf hs.measurableSet]
    exact sourceSphere3Swap01Sphere_toSphere_preimage_eq s hs
  · rw [Measure.map_apply hf isOpen_univ.measurableSet]
    exact sourceSphere3Swap01Sphere_toSphere_preimage_eq Set.univ isOpen_univ

theorem sourceSphere3HaarMeasure_ne_zero : sourceSphere3HaarMeasure ≠ 0 := by
  exact Measure.toSphere_ne_zero (μ := (volume : Measure SourceSphere3))

theorem sourceSphere3HaarFinite_ne_zero : sourceSphere3HaarFinite ≠ 0 := by
  apply (MeasureTheory.FiniteMeasure.mass_nonzero_iff sourceSphere3HaarFinite).mp
  have hpos : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass]
    exact MeasureTheory.Measure.measure_univ_pos.mpr sourceSphere3HaarMeasure_ne_zero
  have hposNN : 0 < sourceSphere3HaarFinite.mass := by exact_mod_cast hpos
  exact ne_of_gt hposNN

theorem sourceSphere3UniformProbability_apply (A : Set sourceSphere3NullType) :
    sourceSphere3UniformMeasure A =
      (sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ * sourceSphere3HaarMeasure A := by
  rw [sourceSphere3UniformMeasure, sourceSphere3UniformProbability,
    MeasureTheory.FiniteMeasure.toMeasure_normalize_eq_of_nonzero
      sourceSphere3HaarFinite sourceSphere3HaarFinite_ne_zero]
  simp only [Measure.coe_smul, Pi.smul_apply, Measure.nnreal_smul_coe_apply,
    MeasureTheory.FiniteMeasure.ennreal_mass]
  have hmassEN : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞) := by
    rw [MeasureTheory.FiniteMeasure.ennreal_mass]
    exact MeasureTheory.Measure.measure_univ_pos.mpr sourceSphere3HaarMeasure_ne_zero
  have hmassNN : 0 < sourceSphere3HaarFinite.mass := by exact_mod_cast hmassEN
  rw [ENNReal.coe_inv (ne_of_gt hmassNN)]
  have hmassMeasure : (sourceSphere3HaarFinite.mass : ℝ≥0∞) =
      sourceSphere3HaarMeasure Set.univ :=
    MeasureTheory.FiniteMeasure.ennreal_mass
  have hsetMeasure : (sourceSphere3HaarFinite : Measure sourceSphere3NullType) A =
      sourceSphere3HaarMeasure A := rfl
  rw [hmassMeasure, hsetMeasure]
  have htotal : (sourceSphere3HaarFinite : Measure sourceSphere3NullType) Set.univ =
      sourceSphere3HaarMeasure Set.univ := rfl
  exact congrArg (fun d : ℝ≥0∞ => d⁻¹ * sourceSphere3HaarMeasure A) htotal.symm

def sourceSphere3LatitudeNeighborhood (n : ℕ) : Set sourceSphere3NullType :=
  {x | |x.1.ofLp 2| < 1 / ((n : ℝ) + 2)}

def sourceSphere3LongitudeNeighborhood (n : ℕ) : Set sourceSphere3NullType :=
  {x | |x.1.ofLp 0| < 1 / ((n : ℝ) + 2)}

def sourceSphere3Meridian : Set sourceSphere3NullType :=
  {x | x.1.ofLp 0 = 0}

theorem sourceSphere3LatitudeNeighborhood_iInter :
    (⋂ n, sourceSphere3LatitudeNeighborhood n) = sourceSphere3EquatorForConditioning := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx
    change x.1.ofLp 2 = 0
    by_contra hne
    have hpos : 0 < |x.1.ofLp 2| := abs_pos.mpr hne
    have hev : ∀ᶠ n : ℕ in atTop,
        sourceSphere3LatitudeRadius n < |x.1.ofLp 2| :=
      sourceSphere3LatitudeRadius_tendsto_zero.eventually (Iio_mem_nhds hpos)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hband := hx N
    dsimp [sourceSphere3LatitudeNeighborhood] at hband
    exact (lt_asymm hband (by simpa [sourceSphere3LatitudeNeighborhood,
      sourceSphere3LatitudeRadius] using hN N le_rfl)).elim
  · intro hx n
    change x.1.ofLp 2 = 0 at hx
    change |x.1.ofLp 2| < sourceSphere3LatitudeRadius n
    rw [hx]
    simpa [sourceSphere3LatitudeRadius] using
      (one_div_pos.mpr (show 0 < (n : ℝ) + 2 by positivity))

theorem sourceSphere3LongitudeNeighborhood_iInter :
    (⋂ n, sourceSphere3LongitudeNeighborhood n) = sourceSphere3Meridian := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx
    by_contra hne
    have hpos : 0 < |x.1.ofLp 0| := abs_pos.mpr hne
    have hev : ∀ᶠ n : ℕ in atTop,
        sourceSphere3LatitudeRadius n < |x.1.ofLp 0| :=
      sourceSphere3LatitudeRadius_tendsto_zero.eventually (Iio_mem_nhds hpos)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hband := hx N
    dsimp [sourceSphere3LongitudeNeighborhood] at hband
    exact (lt_asymm hband (by simpa [sourceSphere3LongitudeNeighborhood,
      sourceSphere3LatitudeRadius] using hN N le_rfl)).elim
  · intro hx n
    dsimp [sourceSphere3Meridian] at hx
    change |x.1.ofLp 0| < sourceSphere3LatitudeRadius n
    rw [hx]
    simpa [sourceSphere3LatitudeRadius] using
      (one_div_pos.mpr (show 0 < (n : ℝ) + 2 by positivity))

def sourceSphere3TestFunction (x : sourceSphere3NullType) : ℝ :=
  (x.1.ofLp 0) ^ 2

/-- The source's event-conditioned expectation, written on the actual
normalized uniform sphere probability. -/
noncomputable def sourceSphere3EventConditionalExpectation
    (A : Set sourceSphere3NullType) : ℝ :=
  (∫ x in A, sourceSphere3TestFunction x ∂sourceSphere3UniformMeasure) /
    (sourceSphere3UniformMeasure A).toReal

private theorem sourceSphere3_coordinate_square_sum (x : sourceSphere3NullType) :
    (x.1.ofLp 0) ^ 2 + (x.1.ofLp 1) ^ 2 + (x.1.ofLp 2) ^ 2 = 1 := by
  have hnorm : ‖x.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using x.2
  rw [PiLp.norm_eq_of_L2] at hnorm
  simp only [Real.norm_eq_abs] at hnorm
  have hnonneg : 0 ≤ ∑ i : Fin 3, (x.1.ofLp i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum : (∑ i : Fin 3, (x.1.ofLp i) ^ 2) = 1 := by
    have hsq := congrArg (fun y : ℝ => y ^ 2) hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [Real.sq_sqrt hnonneg] at hsq
    norm_num at hsq
    exact hsq
  simpa [Fin.sum_univ_three] using hsum

private theorem sourceSphere3_coordinateSquare_integrable (i : Fin 3) :
    Integrable (fun x : sourceSphere3NullType => (x.1.ofLp i) ^ 2)
      sourceSphere3UniformMeasure := by
  have hbound : ∀ᵐ x ∂sourceSphere3UniformMeasure,
      ‖(x.1.ofLp i) ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    have hsum := sourceSphere3_coordinate_square_sum x
    have hle : (x.1.ofLp i) ^ 2 ≤ 1 := by
      have hcoord := Finset.single_le_sum
        (s := Finset.univ) (f := fun j : Fin 3 => (x.1.ofLp j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsumSq : ∑ j : Fin 3, (x.1.ofLp j) ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using hsum
      calc
        (x.1.ofLp i) ^ 2 ≤ ∑ j : Fin 3, (x.1.ofLp j) ^ 2 := hcoord
        _ = 1 := hsumSq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle
  exact Integrable.of_bound (by fun_prop) 1 hbound

theorem sourceSphere3LatitudeNeighborhood_eq_existing (n : ℕ) :
    sourceSphere3LatitudeNeighborhood n = sourceSphere3LatitudeBandAt n := by
  ext x
  simp [sourceSphere3LatitudeNeighborhood, sourceSphere3LatitudeBandAt,
    sourceSphere3LatitudeRadius, sourceSphere3LatitudeBand]

theorem sourceSphere3LatitudeNeighborhood_has_positive_probability (n : ℕ) :
    0 < sourceSphere3UniformMeasure (sourceSphere3LatitudeNeighborhood n) := by
  rw [sourceSphere3UniformProbability_apply]
  have hmass : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass]
    exact MeasureTheory.Measure.measure_univ_pos.mpr sourceSphere3HaarMeasure_ne_zero
  have hset : 0 < sourceSphere3HaarMeasure (sourceSphere3LatitudeNeighborhood n) := by
    rw [sourceSphere3LatitudeNeighborhood_eq_existing]
    exact sourceSphere3LatitudeBandAt_has_positive_measure n
  have hinv : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  exact ENNReal.mul_pos (ne_of_gt hinv) (ne_of_gt hset)

theorem sourceSphere3LatitudeNeighborhood_isOpen (n : ℕ) :
    IsOpen (sourceSphere3LatitudeNeighborhood n) := by
  change IsOpen ((fun x : sourceSphere3NullType => |x.1.ofLp 2|) ⁻¹'
    Iio (1 / ((n : ℝ) + 2)))
  exact isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 2).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val)))

private noncomputable def sourceSphere3Swap01SphereHomeomorph :
    sourceSphere3NullType ≃ₜ sourceSphere3NullType := by
  refine ⟨{ toFun := sourceSphere3Swap01Sphere
            invFun := sourceSphere3Swap01Sphere
            left_inv := sourceSphere3Swap01Sphere_involutive
            right_inv := sourceSphere3Swap01Sphere_involutive }, ?_, ?_⟩
  · exact (sourceSphere3Swap01Isometry.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => (sourceSphere3Swap01Sphere x).2)
  · exact (sourceSphere3Swap01Isometry.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => (sourceSphere3Swap01Sphere x).2)

private theorem sourceSphere3Swap01Sphere_uniform_measurePreserving :
    MeasurePreserving sourceSphere3Swap01Sphere sourceSphere3UniformMeasure
      sourceSphere3UniformMeasure := by
  have hf : Measurable sourceSphere3Swap01Sphere := by
    exact ((sourceSphere3Swap01Isometry.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => (sourceSphere3Swap01Sphere x).2)).measurable
  refine ⟨hf, ?_⟩
  have hgen : (inferInstance : MeasurableSpace sourceSphere3NullType) =
      MeasurableSpace.generateFrom {s | IsOpen s} := by
    rw [BorelSpace.measurable_eq (α := sourceSphere3NullType), borel]
  apply MeasureTheory.ext_of_generate_finite {s | IsOpen s} hgen isPiSystem_isOpen
  · intro s hs
    change IsOpen s at hs
    rw [Measure.map_apply hf hs.measurableSet,
      sourceSphere3UniformProbability_apply, sourceSphere3UniformProbability_apply]
    rw [sourceSphere3Swap01Sphere_toSphere_preimage_eq s hs]
  · rw [Measure.map_apply hf isOpen_univ.measurableSet,
      sourceSphere3UniformProbability_apply, sourceSphere3UniformProbability_apply]
    rw [sourceSphere3Swap01Sphere_toSphere_preimage_eq Set.univ isOpen_univ]

private theorem sourceSphere3LatitudeNeighborhood_swap_invariant (n : ℕ) :
    sourceSphere3Swap01Sphere ⁻¹' sourceSphere3LatitudeNeighborhood n =
      sourceSphere3LatitudeNeighborhood n := by
  ext x
  simp [sourceSphere3LatitudeNeighborhood, sourceSphere3Swap01Sphere,
    sourceSphere3Swap01, Equiv.swap_apply_of_ne_of_ne]

theorem sourceSphere3LatitudeConditionalMoment_swap_eq (n : ℕ) :
    (∫ x in sourceSphere3LatitudeNeighborhood n,
        (x.1.ofLp 0) ^ 2 ∂sourceSphere3UniformMeasure) =
      (∫ x in sourceSphere3LatitudeNeighborhood n,
        (x.1.ofLp 1) ^ 2 ∂sourceSphere3UniformMeasure) := by
  have hrest := sourceSphere3Swap01Sphere_uniform_measurePreserving.restrict_preimage
    (sourceSphere3LatitudeNeighborhood_isOpen n).measurableSet
  rw [sourceSphere3LatitudeNeighborhood_swap_invariant] at hrest
  have h := hrest.integral_comp
    sourceSphere3Swap01SphereHomeomorph.measurableEmbedding
    (fun x : sourceSphere3NullType => (x.1.ofLp 1) ^ 2)
  simpa [sourceSphere3Swap01Sphere, sourceSphere3Swap01,
    sourceSphere3LatitudeNeighborhood] using h


theorem sourceSphere3LongitudeNeighborhood_isOpen (n : ℕ) :
    IsOpen (sourceSphere3LongitudeNeighborhood n) := by
  change IsOpen ((fun x : sourceSphere3NullType => |x.1.ofLp 0|) ⁻¹'
    Iio (1 / ((n : ℝ) + 2)))
  exact isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 0).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val)))

theorem sourceSphere3LongitudeNeighborhood_nonempty (n : ℕ) :
    (sourceSphere3LongitudeNeighborhood n).Nonempty := by
  let v : SourceSphere3 := EuclideanSpace.single 2 1
  have hv : ‖v‖ = 1 := by simp [v]
  let p : sourceSphere3NullType := ⟨v, by
    simpa [Metric.mem_sphere, dist_zero_right] using hv⟩
  refine ⟨p, ?_⟩
  simp [sourceSphere3LongitudeNeighborhood, p, v]
  positivity

theorem sourceSphere3LongitudeNeighborhood_has_positive_probability (n : ℕ) :
    0 < sourceSphere3UniformMeasure (sourceSphere3LongitudeNeighborhood n) := by
  have hraw : 0 < sourceSphere3HaarMeasure (sourceSphere3LongitudeNeighborhood n) :=
    pos_iff_ne_zero.mpr <| Measure.IsOpenPosMeasure.open_pos _
      (sourceSphere3LongitudeNeighborhood_isOpen n)
      (sourceSphere3LongitudeNeighborhood_nonempty n)
  rw [sourceSphere3UniformProbability_apply]
  have hmass : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass]
    exact MeasureTheory.Measure.measure_univ_pos.mpr sourceSphere3HaarMeasure_ne_zero
  have hinv : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  exact ENNReal.mul_pos (ne_of_gt hinv) (ne_of_gt hraw)

private theorem sourceSphere3LongitudeConditionalMoment_bounds (n : ℕ) :
    0 ≤ sourceSphere3EventConditionalExpectation
        (sourceSphere3LongitudeNeighborhood n) ∧
      sourceSphere3EventConditionalExpectation
        (sourceSphere3LongitudeNeighborhood n) ≤
          sourceSphere3LatitudeRadius n ^ 2 := by
  let A := sourceSphere3LongitudeNeighborhood n
  have hA : MeasurableSet A := (sourceSphere3LongitudeNeighborhood_isOpen n).measurableSet
  have hprob : 0 < sourceSphere3UniformMeasure A :=
    sourceSphere3LongitudeNeighborhood_has_positive_probability n
  have hm : 0 < (sourceSphere3UniformMeasure A).toReal :=
    ENNReal.toReal_pos (ne_of_gt hprob) (ne_of_lt (measure_lt_top _ _))
  have hfun : IntegrableOn sourceSphere3TestFunction A sourceSphere3UniformMeasure :=
    (sourceSphere3_coordinateSquare_integrable 0).mono_measure Measure.restrict_le_self
  have hconst : IntegrableOn (fun _ : sourceSphere3NullType =>
      sourceSphere3LatitudeRadius n ^ 2) A sourceSphere3UniformMeasure :=
    integrableOn_const (measure_lt_top _ _).ne (by finiteness)
  have hupper : (∫ x in A, sourceSphere3TestFunction x ∂sourceSphere3UniformMeasure) ≤
      (sourceSphere3UniformMeasure A).toReal * sourceSphere3LatitudeRadius n ^ 2 := by
    calc
      (∫ x in A, sourceSphere3TestFunction x ∂sourceSphere3UniformMeasure) ≤
          ∫ x in A, sourceSphere3LatitudeRadius n ^ 2 ∂sourceSphere3UniformMeasure :=
        setIntegral_mono_on hfun hconst hA (by
          intro x hx
          have hx' : |x.1.ofLp 0| < sourceSphere3LatitudeRadius n := by
            simpa [A, sourceSphere3LongitudeNeighborhood, sourceSphere3LatitudeRadius] using hx
          change (x.1.ofLp 0) ^ 2 ≤ sourceSphere3LatitudeRadius n ^ 2
          have hcoord := abs_lt.mp hx'
          nlinarith [sq_nonneg (x.1.ofLp 0), sq_nonneg (sourceSphere3LatitudeRadius n)])
      _ = (sourceSphere3UniformMeasure A).toReal * sourceSphere3LatitudeRadius n ^ 2 := by
        rw [setIntegral_const]
        simp [Measure.real]
  have hlower : 0 ≤
      ∫ x in A, sourceSphere3TestFunction x ∂sourceSphere3UniformMeasure :=
    setIntegral_nonneg hA (by intro x hx; exact sq_nonneg _)
  constructor
  · unfold sourceSphere3EventConditionalExpectation
    exact div_nonneg hlower hm.le
  · unfold sourceSphere3EventConditionalExpectation
    exact (div_le_iff₀ hm).2 (by simpa [mul_comm] using hupper)

theorem sourceSphere3LongitudeConditionalExpectation_tendsto_zero :
    Tendsto (fun n => sourceSphere3EventConditionalExpectation
      (sourceSphere3LongitudeNeighborhood n)) atTop (𝓝 0) := by
  have hrad := sourceSphere3LatitudeRadius_tendsto_zero
  have hradSq : Tendsto (fun n => sourceSphere3LatitudeRadius n ^ 2)
      atTop (𝓝 (0 : ℝ)) := by simpa using hrad.pow 2
  apply squeeze_zero
    (fun n => (sourceSphere3LongitudeConditionalMoment_bounds n).1)
    (fun n => (sourceSphere3LongitudeConditionalMoment_bounds n).2)
  exact hradSq

private theorem sourceSphere3LatitudeMoment_identity (n : ℕ) :
    2 * (∫ x in sourceSphere3LatitudeNeighborhood n,
        (x.1.ofLp 0) ^ 2 ∂sourceSphere3UniformMeasure) +
      (∫ x in sourceSphere3LatitudeNeighborhood n,
        (x.1.ofLp 2) ^ 2 ∂sourceSphere3UniformMeasure) =
      (sourceSphere3UniformMeasure (sourceSphere3LatitudeNeighborhood n)).toReal := by
  let A := sourceSphere3LatitudeNeighborhood n
  let f0 := fun x : sourceSphere3NullType => (x.1.ofLp 0) ^ 2
  let f1 := fun x : sourceSphere3NullType => (x.1.ofLp 1) ^ 2
  let f2 := fun x : sourceSphere3NullType => (x.1.ofLp 2) ^ 2
  have hA : MeasurableSet A := (sourceSphere3LatitudeNeighborhood_isOpen n).measurableSet
  have hi0 : IntegrableOn f0 A sourceSphere3UniformMeasure :=
    (sourceSphere3_coordinateSquare_integrable 0).mono_measure Measure.restrict_le_self
  have hi1 : IntegrableOn f1 A sourceSphere3UniformMeasure :=
    (sourceSphere3_coordinateSquare_integrable 1).mono_measure Measure.restrict_le_self
  have hi2 : IntegrableOn f2 A sourceSphere3UniformMeasure :=
    (sourceSphere3_coordinateSquare_integrable 2).mono_measure Measure.restrict_le_self
  have hsplit : (∫ x in A, f0 x + f1 x + f2 x ∂sourceSphere3UniformMeasure) =
      (∫ x in A, f0 x ∂sourceSphere3UniformMeasure) +
        (∫ x in A, f1 x ∂sourceSphere3UniformMeasure) +
        (∫ x in A, f2 x ∂sourceSphere3UniformMeasure) := by
    change (∫ x, ((f0 + f1) x) + f2 x ∂(sourceSphere3UniformMeasure.restrict A)) =
      (∫ x, f0 x ∂(sourceSphere3UniformMeasure.restrict A)) +
        (∫ x, f1 x ∂(sourceSphere3UniformMeasure.restrict A)) +
        (∫ x, f2 x ∂(sourceSphere3UniformMeasure.restrict A))
    rw [integral_add (μ := sourceSphere3UniformMeasure.restrict A)
      (hi0.add hi1) hi2]
    have h01 : (∫ x, (f0 + f1) x ∂(sourceSphere3UniformMeasure.restrict A)) =
        (∫ x, f0 x ∂(sourceSphere3UniformMeasure.restrict A)) +
          (∫ x, f1 x ∂(sourceSphere3UniformMeasure.restrict A)) := by
      simpa only [Pi.add_apply] using
        (integral_add (μ := sourceSphere3UniformMeasure.restrict A) hi0 hi1)
    rw [h01]
  have hpoint : ∫ x in A, f0 x + f1 x + f2 x ∂sourceSphere3UniformMeasure =
      ∫ x in A, (1 : ℝ) ∂sourceSphere3UniformMeasure := by
    apply setIntegral_congr_fun hA
    intro x hx
    exact sourceSphere3_coordinate_square_sum x
  have hconst : ∫ x in A, (1 : ℝ) ∂sourceSphere3UniformMeasure =
      (sourceSphere3UniformMeasure A).toReal := by
    rw [setIntegral_const]
    simp [Measure.real]
  have hswap := sourceSphere3LatitudeConditionalMoment_swap_eq n
  change (∫ x in A, f0 x ∂sourceSphere3UniformMeasure) =
      (∫ x in A, f1 x ∂sourceSphere3UniformMeasure) at hswap
  calc
    2 * (∫ x in A, f0 x ∂sourceSphere3UniformMeasure) +
        (∫ x in A, f2 x ∂sourceSphere3UniformMeasure)
        = (∫ x in A, f0 x ∂sourceSphere3UniformMeasure) +
          (∫ x in A, f1 x ∂sourceSphere3UniformMeasure) +
          (∫ x in A, f2 x ∂sourceSphere3UniformMeasure) := by rw [hswap]; ring
    _ = ∫ x in A, f0 x + f1 x + f2 x ∂sourceSphere3UniformMeasure := hsplit.symm
    _ = (sourceSphere3UniformMeasure A).toReal := hpoint.trans hconst

private theorem sourceSphere3LatitudeVerticalMoment_bounds (n : ℕ) :
    0 ≤ (∫ x in sourceSphere3LatitudeNeighborhood n,
        (x.1.ofLp 2) ^ 2 ∂sourceSphere3UniformMeasure) ∧
      (∫ x in sourceSphere3LatitudeNeighborhood n,
        (x.1.ofLp 2) ^ 2 ∂sourceSphere3UniformMeasure) ≤
        (sourceSphere3UniformMeasure (sourceSphere3LatitudeNeighborhood n)).toReal *
          sourceSphere3LatitudeRadius n ^ 2 := by
  let A := sourceSphere3LatitudeNeighborhood n
  have hA : MeasurableSet A := (sourceSphere3LatitudeNeighborhood_isOpen n).measurableSet
  have hfun : IntegrableOn (fun x : sourceSphere3NullType => (x.1.ofLp 2) ^ 2)
      A sourceSphere3UniformMeasure :=
    (sourceSphere3_coordinateSquare_integrable 2).mono_measure Measure.restrict_le_self
  have hconst : IntegrableOn (fun _ : sourceSphere3NullType =>
      sourceSphere3LatitudeRadius n ^ 2) A sourceSphere3UniformMeasure :=
    integrableOn_const (measure_lt_top _ _).ne (by finiteness)
  have hupper : (∫ x in A, (x.1.ofLp 2) ^ 2 ∂sourceSphere3UniformMeasure) ≤
      (sourceSphere3UniformMeasure A).toReal * sourceSphere3LatitudeRadius n ^ 2 := by
    calc
      (∫ x in A, (x.1.ofLp 2) ^ 2 ∂sourceSphere3UniformMeasure) ≤
          ∫ x in A, sourceSphere3LatitudeRadius n ^ 2 ∂sourceSphere3UniformMeasure :=
        setIntegral_mono_on hfun hconst hA (by
          intro x hx
          have hx' : |x.1.ofLp 2| < sourceSphere3LatitudeRadius n := by
            simpa [A, sourceSphere3LatitudeNeighborhood, sourceSphere3LatitudeRadius] using hx
          change (x.1.ofLp 2) ^ 2 ≤ sourceSphere3LatitudeRadius n ^ 2
          have hcoord := abs_lt.mp hx'
          nlinarith [sq_nonneg (x.1.ofLp 2), sq_nonneg (sourceSphere3LatitudeRadius n)])
      _ = (sourceSphere3UniformMeasure A).toReal * sourceSphere3LatitudeRadius n ^ 2 := by
        rw [setIntegral_const]
        simp [Measure.real]
  constructor
  · exact setIntegral_nonneg hA (by intro x hx; exact sq_nonneg _)
  · exact hupper

theorem sourceSphere3LatitudeConditionalExpectation_tendsto_half :
    Tendsto (fun n => sourceSphere3EventConditionalExpectation
      (sourceSphere3LatitudeNeighborhood n)) atTop (𝓝 (1 / 2 : ℝ)) := by
  let E := fun n => sourceSphere3EventConditionalExpectation
    (sourceSphere3LatitudeNeighborhood n)
  have hradSq : Tendsto (fun n => sourceSphere3LatitudeRadius n ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using sourceSphere3LatitudeRadius_tendsto_zero.pow 2
  have hgapBounds : ∀ n, 0 ≤ 1 / 2 - E n ∧
      1 / 2 - E n ≤ sourceSphere3LatitudeRadius n ^ 2 / 2 := by
    intro n
    let A := sourceSphere3LatitudeNeighborhood n
    let I0 := ∫ x in A, (x.1.ofLp 0) ^ 2 ∂sourceSphere3UniformMeasure
    let I2 := ∫ x in A, (x.1.ofLp 2) ^ 2 ∂sourceSphere3UniformMeasure
    let m := (sourceSphere3UniformMeasure A).toReal
    have hprob : 0 < sourceSphere3UniformMeasure A :=
      sourceSphere3LatitudeNeighborhood_has_positive_probability n
    have hm : 0 < m := by
      dsimp [m]
      exact ENNReal.toReal_pos hprob.ne' (measure_lt_top _ _).ne
    have hid := sourceSphere3LatitudeMoment_identity n
    have hmoment : 2 * I0 + I2 = m := by
      dsimp [I0, I2, m, A] at *
      exact hid
    have hv := sourceSphere3LatitudeVerticalMoment_bounds n
    have hlow : 0 ≤ I2 := by dsimp [I2, A]; exact hv.1
    have hup : I2 ≤ m * sourceSphere3LatitudeRadius n ^ 2 := by
      dsimp [I2, m, A]
      simpa [mul_comm] using hv.2
    have hE : E n = I0 / m := by
      dsimp [E, I0, m, A, sourceSphere3EventConditionalExpectation]
      rfl
    have hformula : E n = 1 / 2 - I2 / (2 * m) := by
      rw [hE]
      field_simp [ne_of_gt hm]
      nlinarith [hmoment]
    have hdelta0 : 0 ≤ I2 / (2 * m) := by positivity
    have hdelta : I2 / (2 * m) ≤ sourceSphere3LatitudeRadius n ^ 2 / 2 := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * m) (by norm_num : (0:ℝ) < 2)).2
      nlinarith [hup]
    rw [hformula]
    constructor <;> linarith
  have hradHalf : Tendsto (fun n => sourceSphere3LatitudeRadius n ^ 2 / 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using hradSq.div_const 2
  have hgap : Tendsto (fun n => 1 / 2 - E n) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun n => (hgapBounds n).1) (fun n => (hgapBounds n).2)
    exact hradHalf
  have hconst : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds
  have hfun : (fun n => E n) = fun n => (1 / 2 : ℝ) - (1 / 2 - E n) := by
    funext n
    ring
  rw [hfun]
  simpa using hconst.sub hgap

theorem sourceSphere3ConditionalExpectation_eq_normalized_event_integral
    (A : Set sourceSphere3NullType)
    (hA : 0 < sourceSphere3UniformMeasure A) :
    sourceSphere3EventConditionalExpectation A =
      (∫ x in A, sourceSphere3TestFunction x ∂sourceSphere3UniformMeasure) /
        (sourceSphere3UniformMeasure A).toReal := rfl

end ProSto.Conditioning
