import ProSto.Basics.StableLevyM1IntegratedLastIncrement

/-! Actual original-space whole-half-line polygon/step M1 distance has
vanishing expectation. The deterministic horizon comparison, actual
increment laws and Fubini derive the bound; no tightness, coupling error,
first moment or path-limit contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1OriginalPolygonDistance {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  dist (stableLevyOriginalLocalM1Trajectory X μ a n ω) (stableLevyOriginalPolygonalLocalM1Trajectory X μ a n ω)

theorem stableLevyOriginalLocalM1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalLocalM1Trajectory X μ a n) :=
  stableLevyLocalM1PathOfJ1_continuous.measurable.comp
    (stableLevyLocalJ1PhysicalEquiv_continuous.measurable.comp (stableLevyOriginalLocalJ1Trajectory_measurable X hm μ a n))

theorem stableLevyM1OriginalPolygonDistance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (stableLevyM1OriginalPolygonDistance X μ a n) :=
  (stableLevyOriginalLocalM1Trajectory_measurable X hm μ a n).dist
    (stableLevyOriginalPolygonalLocalM1Trajectory_measurable X hm μ a n)

theorem stableLevyLocalM1Path_dist_le_one (x y : StableLevyLocalM1Path) : dist x y ≤ 1 := by
  have hh := integral_mono (stableLevyLocalM1Integrand_integrable x.path y.path)
    (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 => (1 : ℝ)) stableLevyLocalJ1HorizonLaw)
    (fun H => min_le_left 1 (stableLevyLocalM1PhysicalHorizonDistance x.path y.path H))
  change (∫ H,stableLevyLocalM1Integrand x.path y.path H ∂stableLevyLocalJ1HorizonLaw) ≤ 1
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem stableLevyM1OriginalPolygonDistance_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) : Integrable (stableLevyM1OriginalPolygonDistance X μ a n) P := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) (stableLevyM1OriginalPolygonDistance_measurable X hm μ a n).aestronglyMeasurable
  exact Eventually.of_forall (fun ω => by
    change ‖dist (stableLevyOriginalLocalM1Trajectory X μ a n ω) (stableLevyOriginalPolygonalLocalM1Trajectory X μ a n ω)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
    exact stableLevyLocalM1Path_dist_le_one _ _)

theorem stableLevyM1_original_polygon_distance_pathwise {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (ω : Ω) :
    stableLevyM1OriginalPolygonDistance X μ a n ω ≤ 1/(n : ℝ)+stableLevyM1OriginalIntegratedLastIncrement X μ a n ω := by
  have hc := stableLevyM1OriginalLastIncrement_horizon_integrable X hm μ a n ω
  have hh := integral_mono
    (stableLevyLocalM1Integrand_integrable (stableLevyOriginalLocalJ1Trajectory X μ a n ω)
      (stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω))
    ((integrable_const (1/(n : ℝ))).add hc)
    (fun H => stableLevyM1_original_horizon_capped_bound X μ a n hn H ω)
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const (1/(n : ℝ))) hc] at hh
  change (∫ H,stableLevyLocalM1Integrand (stableLevyOriginalLocalJ1Trajectory X μ a n ω)
    (stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω) H ∂stableLevyLocalJ1HorizonLaw) ≤
      1/(n : ℝ)+(∫ H,min 1 |stableLevyM1OriginalLastIncrement X μ a n H ω| ∂stableLevyLocalJ1HorizonLaw)
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem stableLevyM1_original_polygon_mean_distance_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) :
    (∫ ω,stableLevyM1OriginalPolygonDistance X μ a n ω ∂P) ≤ 1/(n : ℝ)+stableLevyM1CappedIncrementMean μ a n := by
  have hi := stableLevyM1OriginalIntegratedLastIncrement_integrable P X hm μ a n
  have hh := integral_mono (stableLevyM1OriginalPolygonDistance_integrable P X hm μ a n)
    ((integrable_const (1/(n : ℝ))).add hi)
    (stableLevyM1_original_polygon_distance_pathwise X hm μ a n hn)
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const (1/(n : ℝ))) hi,
    stableLevyM1OriginalIntegratedLastIncrement_expectation P X hm μ hl a n] at hh
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem stableLevyM1_original_polygon_mean_distance_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => ∫ ω,stableLevyM1OriginalPolygonDistance X μ a n ω ∂P) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hb := hinv.add (stableLevyM1CappedIncrementMean_tendsto_zero μ a ha)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [zero_add] using hb)
  · exact Eventually.of_forall (fun n => integral_nonneg (fun ω => dist_nonneg))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact stableLevyM1_original_polygon_mean_distance_bound P X hm μ hl a n hn

end ProSto.Basics
