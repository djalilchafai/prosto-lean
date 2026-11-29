import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ConditionalProbability

/-! Reduction of a scalar Gaussian modulo a positive real period,
as in `ch-gaussiennes.tex` lines 481–482. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Gaussian

private theorem shifted_density_distance :
    Tendsto (fun d : ℝ => ∫ z, |gaussianPDFReal d 1 z - gaussianPDFReal 0 1 z|)
      (𝓝 0) (𝓝 0) := by
  let p := fun d : ℝ => gaussianPDFReal d 1
  have hmin : Tendsto (fun d : ℝ => ∫ z, min (p d z) (p 0 z))
      (𝓝 0) (𝓝 (∫ z, p 0 z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (p 0)
    · exact .of_forall fun d => ((measurable_gaussianPDFReal _ _).min
        (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
    · exact .of_forall fun d => .of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
        exact min_le_right _ _
    · exact integrable_gaussianPDFReal _ _
    · exact .of_forall fun z => by
        have h : Continuous (fun d : ℝ => min (p d z) (p 0 z)) := by
          dsimp [p, gaussianPDFReal]
          fun_prop
        simpa only [min_self] using h.tendsto 0
  have he (d : ℝ) : (∫ z, |p d z - p 0 z|) = 2 - 2 * ∫ z, min (p d z) (p 0 z) := by
    have hi (b : ℝ) : Integrable (p b) := integrable_gaussianPDFReal _ _
    have hmi : Integrable (fun z => min (p d z) (p 0 z)) := (hi d).inf (hi 0)
    calc
      _ = ∫ z, p d z + p 0 z - 2 * min (p d z) (p 0 z) := by
        apply integral_congr_ae
        exact .of_forall fun z => by rcases le_total (p d z) (p 0 z) with h | h <;>
          simp [abs_of_nonpos, abs_of_nonneg, h, sub_nonneg] <;> linarith
      _ = _ := by
        rw [integral_sub (f := fun z => p d z + p 0 z) ((hi d).add (hi 0)) (hmi.const_mul 2), integral_add (hi d) (hi 0), integral_const_mul]
        simp [p, integral_gaussianPDFReal_eq_one _ one_ne_zero]
        ring
  change Tendsto (fun d => ∫ z, |p d z - p 0 z|) _ _
  simp_rw [he]
  simpa [p, integral_gaussianPDFReal_eq_one _ one_ne_zero] using
    (tendsto_const_nhds (x := (2 : ℝ))).sub (hmin.const_mul 2)

private theorem shifted_test_bound (d : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    ‖(∫ z, g z ∂gaussianReal d 1) - ∫ z, g z ∂gaussianReal 0 1‖ ≤
      C * ∫ z, |gaussianPDFReal d 1 z - gaussianPDFReal 0 1 z| := by
  let p := fun b : ℝ => gaussianPDFReal b 1
  have hi (b : ℝ) : Integrable (fun z => p b z * g z) := by
    apply ((integrable_gaussianPDFReal b 1).mul_const C).mono'
      (((measurable_gaussianPDFReal b 1).mul hg).aestronglyMeasurable)
    exact .of_forall fun z => by
      change ‖p b z * g z‖ ≤ p b z * C
      rw [norm_mul, Real.norm_eq_abs (p b z), abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (hC z) (gaussianPDFReal_nonneg _ _ _)
  simp_rw [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  rw [← integral_sub (hi d) (hi 0), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((integrable_gaussianPDFReal d 1).sub
    (integrable_gaussianPDFReal 0 1)).norm.const_mul C) (.of_forall fun z => ?_)
  change ‖p d z * g z - p 0 z * g z‖ ≤ C * |p d z - p 0 z|
  rw [← sub_mul, norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)

private theorem broad_gaussian_translation (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ z, ‖g z‖ ≤ C) (u : ℝ) :
    Tendsto (fun t : ℝ≥0 => (∫ x, g (x + u) ∂gaussianReal 0 t) - ∫ x, g x ∂gaussianReal 0 t)
      atTop (𝓝 0) := by
  let a := fun t : ℝ≥0 => Real.sqrt (t : ℝ)
  let d := fun t : ℝ≥0 => u / a t
  have hd : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  apply squeeze_zero_norm' _ (by simpa using (shifted_density_distance.comp hd).const_mul C)
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have ha : a t ≠ 0 := (Real.sqrt_pos.mpr (show (0 : ℝ) < t from ht)).ne'
  have hscale (b : ℝ) : (gaussianReal b 1).map (fun z => a t * z) = gaussianReal (a t * b) t := by
    rw [gaussianReal_map_const_mul]
    congr 1
    simp [a, Real.sq_sqrt t.coe_nonneg]
  have hi (b : ℝ) : (∫ z, g (a t * z) ∂gaussianReal b 1) = ∫ z, g z ∂gaussianReal (a t*b) t := by
    rw [← hscale b, integral_map (by fun_prop : Measurable (fun z => a t * z)).aemeasurable
      hg.aestronglyMeasurable]
  have h := shifted_test_bound (d t) (fun z => g (a t*z)) (hg.comp (by fun_prop)) C (fun _ => hC _)
  rw [hi, hi, mul_zero, show a t * d t = u by dsimp [d]; field_simp] at h
  have hs : (∫ x, g (x + u) ∂gaussianReal 0 t) = ∫ x, g x ∂gaussianReal u t := by
    rw [← integral_map (by fun_prop : Measurable (fun x : ℝ => x + u)).aemeasurable hg.aestronglyMeasurable,
      gaussianReal_map_add_const, zero_add]
  simpa only [hs] using h

private def wrapped (p x : ℝ) : ℝ := x - p * (⌊x / p⌋ : ℤ)

private theorem measurable_wrapped (p : ℝ) : Measurable (wrapped p) := by
  exact measurable_id.sub (measurable_const.mul ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (Int.measurable_floor.comp (measurable_id.div_const p))))

private theorem periodic_wrapped {p : ℝ} (hp : 0 < p) : Function.Periodic (wrapped p) p := by
  intro x
  simp only [wrapped, add_div, div_self hp.ne', Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

private theorem uniform_interval_probability {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure ((volume : Measure ℝ)[|Icc 0 p]) := by
  apply cond_isProbabilityMeasure_of_finite
  · simp [Real.volume_Icc, hp]
  · simp [Real.volume_Icc]

private theorem uniform_period_average {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) (x : ℝ) :
    (∫ u, f (wrapped p (x + u)) ∂((volume : Measure ℝ)[|Icc 0 p])) =
      ∫ u, f u ∂((volume : Measure ℝ)[|Icc 0 p]) := by
  let g := f ∘ wrapped p
  have hper : Function.Periodic g p := fun u => congrArg f (periodic_wrapped hp u)
  simp only [ProbabilityTheory.cond, integral_smul_measure]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.le]
  change (∫ u in 0..p, g (x + u)) = _
  rw [intervalIntegral.integral_comp_add_left, add_zero, hper.intervalIntegral_add_eq x 0, zero_add,
    intervalIntegral.integral_of_le hp.le, ← integral_Ico_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  have hfloor : ⌊u/p⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hu.1 hp.le, (div_lt_one hp).mpr hu.2⟩
  simp [g, wrapped, hfloor]

/-- For a positive period, reducing a centered scalar Gaussian of variance t
to its representative in [0,p) gives weak convergence to normalized Lebesgue
measure on [0,p]. The test limit holds on the original observation spaces. -/
theorem gaussian_modulo_uniform {Ω : ℝ≥0 → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : (t : ℝ≥0) → Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (Z : (t : ℝ≥0) → Ω t → ℝ) (hZ : ∀ t, HasLaw (Z t) (gaussianReal 0 t) (P t))
    (p : ℝ) (hp : 0 < p) :
    let W := fun (t : ℝ≥0) (ω : Ω t) => Z t ω - p * (⌊Z t ω / p⌋ : ℤ)
    ∃ (ν : ℝ≥0 → ProbabilityMeasure ℝ) (U : ProbabilityMeasure ℝ),
      (∀ t, (ν t : Measure ℝ) = (P t).map (W t)) ∧
      (U : Measure ℝ) = (volume : Measure ℝ)[|Icc 0 p] ∧ Tendsto ν atTop (𝓝 U) := by
  let U := (volume : Measure ℝ)[|Icc 0 p]
  let : IsProbabilityMeasure U := uniform_interval_probability hp
  let ν (t : ℝ≥0) : ProbabilityMeasure ℝ :=
    ⟨(gaussianReal 0 t).map (wrapped p), (Measure.isProbabilityMeasure_map_iff (measurable_wrapped p).aemeasurable).2 inferInstance⟩
  refine ⟨ν, U.toProbabilityMeasure, fun t => ?_, rfl, ?_⟩
  · change (gaussianReal 0 t).map (wrapped p) = (P t).map (wrapped p ∘ Z t)
    rw [← (hZ t).map_eq, AEMeasurable.map_map_of_aemeasurable (measurable_wrapped p).aemeasurable (hZ t).aemeasurable]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : ℝ → ℝ := f ∘ wrapped p
  have hg : Measurable g := f.continuous.measurable.comp (measurable_wrapped p)
  have hb (x : ℝ) : ‖g x‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  let A (t : ℝ≥0) (u : ℝ) := ∫ x, g (x + u) ∂gaussianReal 0 t
  let B (t : ℝ≥0) := ∫ x, g x ∂gaussianReal 0 t
  have hi (t : ℝ≥0) : Integrable (fun q : ℝ × ℝ => g (q.2 + q.1)) (U.prod (gaussianReal 0 t)) :=
    (integrable_const ‖f‖).mono' ((hg.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable)
      (.of_forall fun q => hb _)
  have hA (t : ℝ≥0) : Integrable (A t) U := (hi t).integral_prod_left
  have hmean (t : ℝ≥0) : (∫ u, A t u ∂U) = ∫ u, f u ∂U := by
    change (∫ u, ∫ x, g (x+u) ∂gaussianReal 0 t ∂U) = _
    rw [integral_integral_swap (hi t)]
    simp only [show ∀ x, (∫ u, g (x+u) ∂U) = ∫ u, f u ∂U from uniform_period_average hp f,
      integral_const, probReal_univ, one_smul]
  have hlim : Tendsto (fun t => ∫ u, A t u - B t ∂U) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂U)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖ + ‖f‖)
    · exact .of_forall fun t => (hA t).aestronglyMeasurable.sub aestronglyMeasurable_const
    · refine .of_forall fun t => .of_forall fun u => (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · simpa [A] using (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 t)
          (.of_forall fun x => hb (x+u)))
      · simpa [B] using (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 t) (.of_forall hb))
    · exact integrable_const _
    · exact .of_forall (broad_gaussian_translation g hg ‖f‖ hb)
  simp only [integral_sub (hA _) (integrable_const _), integral_const, probReal_univ, one_smul, hmean] at hlim
  have hB := (tendsto_const_nhds (x := ∫ u, f u ∂U)).sub hlim
  have hmap (t : ℝ≥0) : (∫ y, f y ∂(ν t : Measure ℝ)) = B t :=
    integral_map (measurable_wrapped p).aemeasurable f.continuous.aestronglyMeasurable
  simpa only [hmap, sub_sub_cancel, sub_zero, Measure.coe_toProbabilityMeasure] using hB

end ProSto.Gaussian
