import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Order.Basic

/-! Source occurrence `ch-conditionnement.tex:claim-991-160`, lines 991–1012.
This is an explicit one-dimensional example showing that conditioning on
shrinking neighborhoods of a null observation can give different limits. The
underlying law is uniform on `[0,1]`, the observed value is the identity, and
the event being conditioned is that the observation is above `1/2`. Symmetric
and asymmetric interval neighborhoods both shrink to `1/2`, but their
conditional event probabilities are constantly `1/2` and `2/3`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Conditioning

noncomputable def sourceUnitIntervalLebesgueLaw : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

theorem sourceUnitIntervalLebesgueLaw_isProbability :
    IsProbabilityMeasure sourceUnitIntervalLebesgueLaw := by
  constructor
  rw [sourceUnitIntervalLebesgueLaw, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

noncomputable def sourceNullEventConditioningRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

noncomputable def sourceSymmetricConditioningSet (n : ℕ) : Set ℝ :=
  Ioc (1 / 2 - sourceNullEventConditioningRadius n)
    (1 / 2 + sourceNullEventConditioningRadius n)

noncomputable def sourceAsymmetricConditioningSet (n : ℕ) : Set ℝ :=
  Ioc (1 / 2 - sourceNullEventConditioningRadius n)
    (1 / 2 + 2 * sourceNullEventConditioningRadius n)

noncomputable def sourcePositiveSide : Set ℝ := Ioi (1 / 2)

noncomputable def sourceConditionalEventRatio (A C : Set ℝ) : ℝ :=
  ((sourceUnitIntervalLebesgueLaw (A ∩ C)).toReal) /
    ((sourceUnitIntervalLebesgueLaw C).toReal)

private theorem source_radius_pos (n : ℕ) :
    0 < sourceNullEventConditioningRadius n := by
  dsimp [sourceNullEventConditioningRadius]
  positivity

private theorem source_radius_le_quarter (n : ℕ) :
    sourceNullEventConditioningRadius n ≤ 1 / 4 := by
  dsimp [sourceNullEventConditioningRadius]
  have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by
    exact_mod_cast Nat.le_add_left 4 n
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 4)]
  nlinarith

theorem sourceNullEventConditioningRadius_tendsto_zero :
    Tendsto sourceNullEventConditioningRadius atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop := by
    apply Filter.tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall fun n => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  unfold sourceNullEventConditioningRadius
  simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hden)

theorem sourceNullEventPoint_has_zero_mass :
    sourceUnitIntervalLebesgueLaw {1 / 2} = 0 := by
  rw [sourceUnitIntervalLebesgueLaw,
    Measure.restrict_apply (measurableSet_singleton (1 / 2 : ℝ))]
  have hsubset : ({(1 / 2 : ℝ)} : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    rintro x rfl
    norm_num
  rw [Set.inter_eq_left.mpr hsubset, Real.volume_singleton]

theorem sourceConditioningSets_contain_null_point (n : ℕ) :
    (1 / 2 : ℝ) ∈ sourceSymmetricConditioningSet n ∧
      (1 / 2 : ℝ) ∈ sourceAsymmetricConditioningSet n := by
  have hr := source_radius_pos n
  constructor <;> simp [sourceSymmetricConditioningSet,
    sourceAsymmetricConditioningSet, mem_Ioc] <;> constructor <;> linarith

/-- Both interval sequences are genuine neighborhoods shrinking to the same
conditioning value. -/
theorem sourceConditioningSets_shrink_to_point (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop,
      sourceSymmetricConditioningSet n ⊆ Ioo (1 / 2 - ε) (1 / 2 + ε)) ∧
    (∀ᶠ n : ℕ in atTop,
      sourceAsymmetricConditioningSet n ⊆ Ioo (1 / 2 - ε) (1 / 2 + ε)) := by
  have hsmallSym : ∀ᶠ n : ℕ in atTop,
      sourceNullEventConditioningRadius n < ε :=
    sourceNullEventConditioningRadius_tendsto_zero.eventually (Iio_mem_nhds hε)
  have hsmallAsym : ∀ᶠ n : ℕ in atTop,
      sourceNullEventConditioningRadius n < ε / 2 :=
    sourceNullEventConditioningRadius_tendsto_zero.eventually
      (Iio_mem_nhds (by linarith))
  constructor
  · filter_upwards [hsmallSym] with n hn
    intro x hx
    simp only [sourceSymmetricConditioningSet, mem_Ioc] at hx
    simp only [mem_Ioo]
    constructor <;> linarith
  · filter_upwards [hsmallAsym] with n hn
    intro x hx
    simp only [sourceAsymmetricConditioningSet, mem_Ioc] at hx
    simp only [mem_Ioo]
    constructor <;> linarith

private theorem source_interval_subset_unit (a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) : Ioc a b ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  exact ⟨le_trans ha (le_of_lt hx.1), le_trans hx.2 hb⟩

private theorem source_unit_interval_restrict_Ioc (a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    sourceUnitIntervalLebesgueLaw (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [sourceUnitIntervalLebesgueLaw, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (source_interval_subset_unit a b ha hb), Real.volume_Ioc]

private theorem source_symmetric_measure (n : ℕ) :
    sourceUnitIntervalLebesgueLaw (sourceSymmetricConditioningSet n) =
      ENNReal.ofReal (2 * sourceNullEventConditioningRadius n) := by
  let r := sourceNullEventConditioningRadius n
  have hr := source_radius_le_quarter n
  have hpos := source_radius_pos n
  have hlo : 0 ≤ 1 / 2 - r := by dsimp [r]; linarith
  have hhi : 1 / 2 + r ≤ 1 := by dsimp [r]; linarith
  have hle : 1 / 2 - r ≤ 1 / 2 + r := by linarith
  rw [show sourceSymmetricConditioningSet n = Ioc (1 / 2 - r) (1 / 2 + r) by
    simp [sourceSymmetricConditioningSet, r]]
  convert source_unit_interval_restrict_Ioc (1 / 2 - r) (1 / 2 + r) hlo hhi hle using 1 <;> congr 1 <;> ring

private theorem source_asymmetric_measure (n : ℕ) :
    sourceUnitIntervalLebesgueLaw (sourceAsymmetricConditioningSet n) =
      ENNReal.ofReal (3 * sourceNullEventConditioningRadius n) := by
  let r := sourceNullEventConditioningRadius n
  have hr := source_radius_le_quarter n
  have hpos := source_radius_pos n
  have hlo : 0 ≤ 1 / 2 - r := by dsimp [r]; linarith
  have hhi : 1 / 2 + 2 * r ≤ 1 := by dsimp [r]; linarith
  have hle : 1 / 2 - r ≤ 1 / 2 + 2 * r := by linarith
  rw [show sourceAsymmetricConditioningSet n = Ioc (1 / 2 - r) (1 / 2 + 2 * r) by
    simp [sourceAsymmetricConditioningSet, r]]
  convert source_unit_interval_restrict_Ioc (1 / 2 - r) (1 / 2 + 2 * r) hlo hhi hle using 1 <;> congr 1 <;> ring

theorem sourceConditioningSets_have_positive_measure (n : ℕ) :
    0 < sourceUnitIntervalLebesgueLaw (sourceSymmetricConditioningSet n) ∧
      0 < sourceUnitIntervalLebesgueLaw (sourceAsymmetricConditioningSet n) := by
  have hr := source_radius_pos n
  rw [source_symmetric_measure n, source_asymmetric_measure n]
  constructor <;> positivity

private theorem source_positive_symmetric_intersection_measure (n : ℕ) :
    sourceUnitIntervalLebesgueLaw
      (sourcePositiveSide ∩ sourceSymmetricConditioningSet n) =
      ENNReal.ofReal (sourceNullEventConditioningRadius n) := by
  let r := sourceNullEventConditioningRadius n
  have hr := source_radius_le_quarter n
  have hpos := source_radius_pos n
  have hhi : 1 / 2 + r ≤ 1 := by dsimp [r]; linarith
  have hset : sourcePositiveSide ∩ sourceSymmetricConditioningSet n =
      Ioc (1 / 2) (1 / 2 + r) := by
    ext x
    simp only [sourcePositiveSide, sourceSymmetricConditioningSet, mem_inter_iff,
      mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨hx, hlow, hhigh⟩
      exact ⟨hx, hhigh⟩
    · rintro ⟨hx, hhigh⟩
      exact ⟨hx, by linarith, hhigh⟩
  rw [hset]
  convert source_unit_interval_restrict_Ioc (1 / 2) (1 / 2 + r)
    (by norm_num) hhi (by linarith) using 1 <;> congr 1 <;> ring

private theorem source_positive_asymmetric_intersection_measure (n : ℕ) :
    sourceUnitIntervalLebesgueLaw
      (sourcePositiveSide ∩ sourceAsymmetricConditioningSet n) =
      ENNReal.ofReal (2 * sourceNullEventConditioningRadius n) := by
  let r := sourceNullEventConditioningRadius n
  have hr := source_radius_le_quarter n
  have hpos := source_radius_pos n
  have hhi : 1 / 2 + 2 * r ≤ 1 := by dsimp [r]; linarith
  have hset : sourcePositiveSide ∩ sourceAsymmetricConditioningSet n =
      Ioc (1 / 2) (1 / 2 + 2 * r) := by
    ext x
    simp only [sourcePositiveSide, sourceAsymmetricConditioningSet, mem_inter_iff,
      mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨hx, hlow, hhigh⟩
      exact ⟨hx, hhigh⟩
    · rintro ⟨hx, hhigh⟩
      exact ⟨hx, by linarith, hhigh⟩
  rw [hset]
  convert source_unit_interval_restrict_Ioc (1 / 2) (1 / 2 + 2 * r)
    (by norm_num) hhi (by linarith) using 1 <;> congr 1 <;> ring

/-- Symmetric shrinking neighborhoods give conditional event probability
`1/2` at every stage. -/
theorem source_symmetric_null_event_conditioning_ratio (n : ℕ) :
    sourceConditionalEventRatio sourcePositiveSide (sourceSymmetricConditioningSet n) =
      1 / 2 := by
  have hr := source_radius_pos n
  simp [sourceConditionalEventRatio, source_positive_symmetric_intersection_measure,
    source_symmetric_measure, ENNReal.toReal_ofReal, hr.le]
  field_simp

/-- Asymmetric shrinking neighborhoods give conditional event probability
`2/3` at every stage, so the limiting answer depends on the chosen
approximation. -/
theorem source_asymmetric_null_event_conditioning_ratio (n : ℕ) :
    sourceConditionalEventRatio sourcePositiveSide (sourceAsymmetricConditioningSet n) =
      2 / 3 := by
  have hr := source_radius_pos n
  simp [sourceConditionalEventRatio, source_positive_asymmetric_intersection_measure,
    source_asymmetric_measure, ENNReal.toReal_ofReal, hr.le]
  field_simp

theorem source_null_event_conditioning_limits_differ :
    Tendsto (fun n => sourceConditionalEventRatio sourcePositiveSide
        (sourceSymmetricConditioningSet n)) atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun n => sourceConditionalEventRatio sourcePositiveSide
        (sourceAsymmetricConditioningSet n)) atTop (𝓝 (2 / 3 : ℝ)) ∧
    (1 / 2 : ℝ) ≠ 2 / 3 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simpa only [source_symmetric_null_event_conditioning_ratio] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)))
  · simpa only [source_asymmetric_null_event_conditioning_ratio] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 / 3 : ℝ)) atTop (𝓝 (2 / 3 : ℝ)))

end ProSto.Conditioning
