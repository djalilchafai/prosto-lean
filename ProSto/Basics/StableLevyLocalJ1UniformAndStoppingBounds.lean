import ProSto.Basics.StableLevyLocalJ1StoppedExtension

/-! Actual uniform-path bounds imply bounds for the derived local J1
metric. Stopping at horizon H changes that metric by at most exp(-H),
for every cadlag path, with no probabilistic or regularity contract. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1_dist_le_of_uniform (x y : StableLevyLocalJ1Path) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ t,dist (x.val t) (y.val t) ≤ ε) : dist x y ≤ ε := by
  have hb (T : ℝ≥0) : stableLevyLocalJ1DistanceIntegrand x y T ≤ ε :=
    (min_le_right _ _).trans (stableLevyJ1_dist_le_of_uniform_bound _ _ ε hε (fun t => h _))
  have hh := integral_mono (stableLevyLocalJ1DistanceIntegrand_integrable x y)
    (integrable_const ε : Integrable (fun _ : ℝ≥0 => ε) stableLevyLocalJ1HorizonLaw) hb
  change (∫ T,stableLevyLocalJ1DistanceIntegrand x y T ∂stableLevyLocalJ1HorizonLaw) ≤ ε
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem stableLevyLocalJ1_stopped_distance_bound (H : ℝ≥0) (hH : 0 < H) (x : StableLevyLocalJ1Path) :
    dist (stableLevyLocalJ1StoppedExtension H hH (stableLevyLocalJ1Restriction x H)) x ≤ Real.exp (-(H : ℝ)) := by
  let y := stableLevyLocalJ1StoppedExtension H hH (stableLevyLocalJ1Restriction x H)
  have hb (T : ℝ≥0) : stableLevyLocalJ1DistanceIntegrand y x T ≤ (Ioi H).indicator (fun _ => (1 : ℝ)) T := by
    by_cases hT : T ≤ H
    · have hEq : stableLevyLocalJ1Restriction y T = stableLevyLocalJ1Restriction x T := by
        apply StableLevyJ1Path.ext
        funext t
        change y.val (stableLevyJ1ScaledTime T t) = x.val (stableLevyJ1ScaledTime T t)
        apply stableLevyLocalJ1StoppedExtension_before H hH x
        exact (mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ T from bot_le)
          (show (⟨t.val,t.property.1⟩ : ℝ≥0) ≤ 1 from t.property.2)).trans hT
      have hnot : T ∉ Ioi H := not_lt.mpr hT
      rw [Set.indicator_of_notMem hnot]
      simp only [stableLevyLocalJ1DistanceIntegrand,hEq,dist_self,min_eq_right (by norm_num : (0 : ℝ) ≤ 1),le_refl]
    · have hmem : T ∈ Ioi H := lt_of_not_ge hT
      rw [Set.indicator_of_mem hmem]
      exact min_le_left _ _
  have hh := integral_mono (stableLevyLocalJ1DistanceIntegrand_integrable y x)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi : Integrable ((Ioi H).indicator (fun _ => (1 : ℝ))) stableLevyLocalJ1HorizonLaw) hb
  change (∫ T,stableLevyLocalJ1DistanceIntegrand y x T ∂stableLevyLocalJ1HorizonLaw) ≤ _
  apply hh.trans_eq
  rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,mul_one,measureReal_def,
    stableLevyLocalJ1HorizonLaw_tail,ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem stableLevyLocalJ1_stopped_tendsto (x : StableLevyLocalJ1Path) :
    Tendsto (fun m : ℕ => stableLevyLocalJ1StoppedExtension ((m : ℝ≥0)+1) (by positivity)
      (stableLevyLocalJ1Restriction x ((m : ℝ≥0)+1))) atTop (𝓝 x) := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m : ℕ => Real.exp (-((m : ℝ)+1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp hm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with m hm
  apply (stableLevyLocalJ1_stopped_distance_bound ((m : ℝ≥0)+1) (by positivity) x).trans_lt
  simpa only [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using hm

end ProSto.Basics
