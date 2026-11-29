import ProSto.Basics.StableLevyM1OriginalPolygonMeanDistance

/-! Actual half-line polygon/step M1 approximation probabilities vanish.
Markov's inequality is applied to the derived mean distance; no desired
path approximation, tightness or convergence contract is a premise. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1_original_polygon_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    P {ω | r < stableLevyM1OriginalPolygonDistance X μ a n ω} ≤
      ENNReal.ofReal ((∫ ω,stableLevyM1OriginalPolygonDistance X μ a n ω ∂P)/r) := by
  have hd := stableLevyM1OriginalPolygonDistance_measurable X hm μ a n
  have hi := stableLevyM1OriginalPolygonDistance_integrable P X hm μ a n
  have hsub : {ω | r < stableLevyM1OriginalPolygonDistance X μ a n ω} ⊆
      {ω | ENNReal.ofReal r ≤ ENNReal.ofReal (stableLevyM1OriginalPolygonDistance X μ a n ω)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal hω.le
  have hh := meas_ge_le_lintegral_div (μ := P) (ENNReal.measurable_ofReal.comp hd).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hr)) ENNReal.ofReal_ne_top
  apply (measure_mono hsub).trans
  apply hh.trans_eq
  simp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun ω => dist_nonneg)),
    ← ENNReal.ofReal_div_of_pos hr]

theorem stableLevyM1_original_polygon_probability_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => P {ω | r < stableLevyM1OriginalPolygonDistance X μ a n ω}) atTop (𝓝 0) := by
  have hmean := stableLevyM1_original_polygon_mean_distance_tendsto_zero P X hm μ hl a ha
  have hb : Tendsto (fun n => ENNReal.ofReal ((∫ ω,stableLevyM1OriginalPolygonDistance X μ a n ω ∂P)/r)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_div,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hmean.div_const r)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    (fun n => stableLevyM1_original_polygon_probability_bound P X hm μ a n r hr)

end ProSto.Basics
