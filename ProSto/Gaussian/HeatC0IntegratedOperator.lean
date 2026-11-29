import ProSto.Gaussian.HeatC0OrbitDerivative

/-! Integrated orbits are bounded linear operators, although the generator
itself need not be bounded. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

def heatC0IntegratedOperator (n : ℕ) (t : ℝ) : HeatC0Space n →L[ℝ] HeatC0Space n :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ s in (0:ℝ)..t, heatC0RealOperator n s f
      map_add' := by
        intro f g
        simp only [heatC0RealOperator,map_add]
        exact intervalIntegral.integral_add
          ((heatC0RealOperator_strongContinuous n f).intervalIntegrable 0 t)
          ((heatC0RealOperator_strongContinuous n g).intervalIntegrable 0 t)
      map_smul' := by
        intro a f
        simp only [heatC0RealOperator,map_smul]
        exact intervalIntegral.integral_smul a _ }
    |t| (fun f => by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := t) (C := ‖f‖)
        (fun s hs => heatC0Action_norm_le (Real.toNNReal s) f)
      simpa [heatC0RealOperator,mul_comm] using hh)

@[simp] theorem heatC0IntegratedOperator_apply (n : ℕ) (t : ℝ) (f : HeatC0Space n) :
    heatC0IntegratedOperator n t f = ∫ s in (0:ℝ)..t, heatC0RealOperator n s f := rfl

theorem heatC0_coe_tendsto_right :
    Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝[>] (0:ℝ≥0)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (NNReal.continuous_coe.tendsto (0:ℝ≥0)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ≥0) < t := ht
    change (0:ℝ) < (t:ℝ)
    exact_mod_cast ht'

theorem heatC0Generator_of_integral_identity {n : ℕ} {f g : HeatC0Space n}
    (hid : ∀ t : ℝ, 0 ≤ t →
      heatC0IntegratedOperator n t g = heatC0RealOperator n t f-f) :
    HeatC0GeneratorHasValue f g := by
  have hc := heatC0RealOperator_strongContinuous n g
  have hd := intervalIntegral.integral_hasDerivAt_right
    (a := (0:ℝ)) (b := (0:ℝ)) (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter volume (𝓝 0)) hc.continuousAt
  have hl := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0:ℝ))
    (by simp)).mp hd.hasDerivWithinAt
  have hr : Tendsto (fun t : ℝ => t⁻¹ • (heatC0RealOperator n t f-f))
      (𝓝[>] 0) (𝓝 g) := by
    have he (t : ℝ) (ht : 0 < t) :
        slope (fun u => ∫ s in (0:ℝ)..u, heatC0RealOperator n s g) 0 t =
          t⁻¹ • (heatC0RealOperator n t f-f) := by
      rw [slope_def_module]
      simp only [sub_zero,intervalIntegral.integral_same]
      exact congrArg (fun h : HeatC0Space n => t⁻¹ • h) (hid t ht.le)
    have hl' : Tendsto (slope (fun u => ∫ s in (0:ℝ)..u, heatC0RealOperator n s g) 0)
        (𝓝[>] 0) (𝓝 g) := by
      simpa only [heatC0RealOperator,Real.toNNReal_zero,heatC0Operator_zero,
        ContinuousLinearMap.id_apply] using hl
    apply hl'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact he t ht
  have hh := hr.comp heatC0_coe_tendsto_right
  unfold HeatC0GeneratorHasValue
  simpa only [Function.comp_def,heatC0RealOperator,Real.toNNReal_coe] using hh

end ProSto.Gaussian
