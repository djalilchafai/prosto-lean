import ProSto.Brownian.ItoSourceLocalEnergyClock
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local energy continuity is derived from càdlàg path boundedness and
ordinary integral continuity. Only the source AE paths are asserted
continuous for the adapted extended clock; exceptional raw paths are not
silently repaired by enlarging the initial sigma algebra. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_cadlag_real_energy_continuous (f : ℝ≥0 → ℝ) (hf : IsCadlag f) :
    Continuous (fun T : ℝ≥0 => ∫ r in Ioc 0 (T : ℝ), (f (Real.toNNReal r))^2) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let N : ℝ≥0 := t+1
  have ht : t < N := by change t < t+1; exact lt_add_one t
  have hi : IntegrableOn (fun r : ℝ => (f (Real.toNNReal r))^2) (Icc 0 (N : ℝ)) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr (itoSource_cadlag_square_integrableOn f hf N)
  have hc := intervalIntegral.continuousOn_primitive hi
  have hcN : ContinuousOn (fun T : ℝ≥0 => ∫ r in Ioc 0 (T : ℝ), (f (Real.toNNReal r))^2) (Iic N) :=
    hc.comp NNReal.continuous_coe.continuousOn (fun s hs => ⟨s.coe_nonneg,hs⟩)
  exact hcN.continuousAt (Iic_mem_nhds ht)

lemma itoSource_cadlag_extended_energy_continuous (f : ℝ≥0 → ℝ) (hf : IsCadlag f) :
    Continuous (fun T : ℝ≥0 => ∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal ((f (Real.toNNReal r))^2)) := by
  have he (T : ℝ≥0) :
      (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal ((f (Real.toNNReal r))^2)) =
      ENNReal.ofReal (∫ r in Ioc 0 (T : ℝ), (f (Real.toNNReal r))^2) :=
    (ofReal_integral_eq_lintegral_ofReal (itoSource_cadlag_square_integrableOn f hf T)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).symm
  have hfun := funext he
  rw [hfun]
  exact ENNReal.continuous_ofReal.comp (itoSource_cadlag_real_energy_continuous f hf)

/-- The actual raw adapted energy clock has continuous paths AE, derived
without local expected-energy or initial-value moment assumptions. -/
theorem sourceItoLocalEnergy_continuous_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun T : ℝ≥0 => sourceItoLocalEnergy H T ω) := by
  filter_upwards [hc] with ω hω
  have he : (fun T : ℝ≥0 => sourceItoLocalEnergy H T ω) =
      (fun T : ℝ≥0 => ∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal ((H (Real.toNNReal r) ω)^2)) :=
    funext (fun T => sourceItoLocalEnergy_eq_pathwiseEnergy H ω hω T)
  rw [he]
  exact itoSource_cadlag_extended_energy_continuous (fun t => H t ω) hω

end
end ProSto.Brownian
