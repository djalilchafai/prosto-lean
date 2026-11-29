import ProSto.Basics.StableLevyDyadicBandEventualBound

/-! An explicitly measurable probability-one set for the actual small-band
series. It is defined by countably many compact supremum inequalities;
no completion of the ambient probability space is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyBandSeriesGood (α p : ℝ) (z : StableLevyBandSeriesSample) : Prop :=
  ∀ m : ℕ,∃ N : ℕ,∀ j : ℕ,N ≤ j →
    stableLevyCenteredCompoundCompactMaximum (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) (m : ℝ≥0) (z j) ≤
      ENNReal.ofReal ((stableLevyDyadicBandEnvelope α j)^2)

theorem stableLevyBandSeriesGood_measurable (α p : ℝ) : MeasurableSet {z | stableLevyBandSeriesGood α p z} := by
  simp only [stableLevyBandSeriesGood,← Set.iInter_ofPred,← Set.iUnion_ofPred]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  exact measurableSet_le ((stableLevyCenteredCompoundCompactMaximum_measurable _ _ _).comp (measurable_pi_apply j)) measurable_const

theorem stableLevyBandSeriesGood_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ z ∂stableLevyBandSeriesInput α p,stableLevyBandSeriesGood α p z := by
  have hh := ae_all_iff.mpr (fun m : ℕ => stableLevyDyadicBandProcess_eventually_uniform_bound α p hα hα2 hp0 hp1 (m : ℝ≥0))
  filter_upwards [hh] with z hz
  intro m
  obtain ⟨N,hN⟩ := hz m
  refine ⟨N,fun j hj => iSup_le (fun t => ?_)⟩
  apply ENNReal.ofReal_le_ofReal
  change (stableLevyDyadicBandProcess α p j z t.val)^2 ≤ (stableLevyDyadicBandEnvelope α j)^2
  have hb := hN j hj t.val t.property
  have hp := mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg (stableLevyDyadicBandEnvelope_pos α j).le (abs_nonneg (stableLevyDyadicBandProcess α p j z t.val)))
  nlinarith [sq_abs (stableLevyDyadicBandProcess α p j z t.val)]

theorem stableLevyBandSeriesGood_eventual_bound (α p : ℝ) (z : StableLevyBandSeriesSample)
    (hz : stableLevyBandSeriesGood α p z) (T : ℝ≥0) :
    ∀ᶠ j in atTop,∀ t : ℝ≥0,t ≤ T → ‖stableLevyDyadicBandProcess α p j z t‖ ≤ stableLevyDyadicBandEnvelope α j := by
  let m : ℕ := Nat.ceil (T : ℝ)
  have hTm : T ≤ (m : ℝ≥0) := by exact_mod_cast (Nat.le_ceil (T : ℝ))
  obtain ⟨N,hN⟩ := hz m
  apply eventually_atTop.mpr
  refine ⟨N,fun j hj t ht => ?_⟩
  have hc : ENNReal.ofReal ((stableLevyDyadicBandProcess α p j z t)^2) ≤
      ENNReal.ofReal ((stableLevyDyadicBandEnvelope α j)^2) :=
    (le_iSup (fun s : Iic (m : ℝ≥0) => ENNReal.ofReal ((stableLevyCenteredCompoundPath (stableLevyDyadicBandLaw α p j)
      (stableLevyDyadicBandRate α p j) (z j) s.val)^2)) ⟨t,ht.trans hTm⟩).trans (hN j hj)
  have hs := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (stableLevyDyadicBandEnvelope α j))).mp hc
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (stableLevyDyadicBandProcess α p j z t),abs_nonneg (stableLevyDyadicBandProcess α p j z t),stableLevyDyadicBandEnvelope_pos α j]

end ProSto.Basics
