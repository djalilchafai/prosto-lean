import ProSto.Basics.StableLevyOriginalPoissonClockMaximum
import ProSto.Basics.StableLevyOriginalPoissonizedTrajectories

/-! Vanishing actual finite-prefix clock deviations at rate max(1,n).
The L2 Doob/Markov bound is O(1/n); positivity and the initial row are
explicit. No clock convergence contract is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

theorem stableLevyPoissonClockMaximum_probability_bound (r : ℝ) (hr : 0 < r) (N : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    sourcePoissonGoodClockLaw r {w | δ < stableLevyPoissonClockMaximum r N w} ≤
      ENNReal.ofReal (4*((N : ℝ)+1)/(r^2*δ^2)) := by
  have hM := stableLevyPoissonClockMaximum_measurable r N
  have hi := (stableLevyPoissonClockMaximum_memLp r hr N).integrable_sq
  have hsub : {w | δ < stableLevyPoissonClockMaximum r N w} ⊆
      {w | ENNReal.ofReal (δ^2) ≤ ENNReal.ofReal ((stableLevyPoissonClockMaximum r N w)^2)} := by
    intro w hw
    apply ENNReal.ofReal_le_ofReal
    change δ < stableLevyPoissonClockMaximum r N w at hw
    nlinarith
  have hh := meas_ge_le_lintegral_div (μ := sourcePoissonGoodClockLaw r)
    (ENNReal.measurable_ofReal.comp (hM.pow_const 2)).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ))) ENNReal.ofReal_ne_top
  apply (measure_mono hsub).trans
  apply hh.trans
  change (∫⁻ w,ENNReal.ofReal ((stableLevyPoissonClockMaximum r N w)^2) ∂sourcePoissonGoodClockLaw r)/ENNReal.ofReal (δ^2) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (4*((N : ℝ)+1)/r^2)/(δ^2) := div_le_div_of_nonneg_right
      (stableLevyPoissonClockMaximum_second r hr N) (sq_nonneg δ)
    _ = _ := by ring

def stableLevyOriginalPoissonClockMaximum (n : ℕ) (H : ℝ≥0) : SourcePoissonGoodClock → ℝ :=
  stableLevyPoissonClockMaximum (stableLevyOriginalPoissonizationRate n) (donskerFloorClock n H)

theorem stableLevy_original_poisson_clock_probability_bound (n : ℕ) (hn : 0 < n)
    (H : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    sourcePoissonGoodClockLaw (stableLevyOriginalPoissonizationRate n)
      {w | δ < stableLevyOriginalPoissonClockMaximum n H w} ≤
        ENNReal.ofReal (4*((H : ℝ)+1)/((n : ℝ)*δ^2)) := by
  have hh := stableLevyPoissonClockMaximum_probability_bound (stableLevyOriginalPoissonizationRate n)
    (stableLevyOriginalPoissonizationRate_positive n) (donskerFloorClock n H) δ hδ
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  rw [stableLevyOriginalPoissonizationRate_eq n hn]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfloor : (donskerFloorClock n H : ℝ) ≤ (n : ℝ)*(H : ℝ) := Nat.floor_le (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hnR) (sq_pos_of_pos hδ))).mpr
  field_simp
  nlinarith

theorem stableLevy_original_poisson_clock_probability_tendsto (H : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => sourcePoissonGoodClockLaw (stableLevyOriginalPoissonizationRate n)
      {w | δ < stableLevyOriginalPoissonClockMaximum n H w}) atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (4*((H : ℝ)+1)/((n : ℝ)*δ^2))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ => 4*((H : ℝ)+1)/((n : ℝ)*δ^2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ))
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact stableLevy_original_poisson_clock_probability_bound n hn H δ hδ

end ProSto.Basics
