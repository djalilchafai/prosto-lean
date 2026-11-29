import ProSto.Conditioning.SourceConditionalDominatedTailErrors
import ProSto.Conditioning.SourceConditionalDecreasingConvergence
import ProSto.Conditioning.SourceSignedConditionalNormBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Full ordinary source conditional DCT, ch-conditionnement.tex453–477:
derive integrability of the limit, construct the actual decreasing errors,
apply conditional MCT to the dominating complement, squeeze actual signed
conditional errors, then use ordinary dominated convergence and L1 contraction.
No raw measurability beyond L1/AE measurability, completeness or target
conditional convergence/bound/approximation contract is assumed. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

theorem sourceSignedCandidate_dominated_convergence
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : ℕ → Ω → ℝ) (Z Y : Ω → ℝ)
    (hX : ∀ n, Integrable (X n) μ) (hY : Integrable Y μ)
    (hBound : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ Y ω)
    (hLimit : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    ∃ hZ : Integrable Z μ,
      (∀ᵐ ω ∂μ, Tendsto (fun n => sourceSignedConditionalCandidate μ B hB (X n) (hX n) ω)
        atTop (𝓝 (sourceSignedConditionalCandidate μ B hB Z hZ ω))) ∧
      Tendsto (fun n => eLpNorm (fun ω => sourceSignedConditionalCandidate μ B hB (X n) (hX n) ω-
        sourceSignedConditionalCandidate μ B hB Z hZ ω) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, |sourceSignedConditionalCandidate μ B hB (X n) (hX n) ω-
        sourceSignedConditionalCandidate μ B hB Z hZ ω| ∂μ) atTop (𝓝 0) := by
  have hb := ae_all_iff.mpr hBound
  have hZ := sourceConditional_dominated_limit_integrable (mΩ := mΩ) μ X Z Y hX hY hb hLimit
  have hD := sourceConditionalTailError_source_properties (mΩ := mΩ) μ X Z Y hX hY hb hLimit
  let D := sourceConditionalTailError X Z
  have hCondD : ∀ᵐ ω ∂μ, Tendsto (fun n => sourceSignedConditionalCandidate μ B hB (D n) (hD.1 n) ω)
      atTop (𝓝 0) := by
    have hh := sourceSignedCandidate_decreasing_to_zero (mΩ := mΩ) μ B hB D (fun ω => 2*Y ω) hD.1 (hY.const_mul 2)
      (hD.2.mono (fun ω h => ⟨fun n => ⟨(h.1 n).1,(h.1 n).2.2⟩,h.2⟩))
    exact hh.mono (fun ω h => h.2)
  have hError (n : ℕ) : (fun ω => |sourceSignedConditionalCandidate μ B hB (X n) (hX n) ω-
      sourceSignedConditionalCandidate μ B hB Z hZ ω|) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (D n) (hD.1 n) := by
    apply (sourceSignedCandidate_abs_sub_le (mΩ := mΩ) μ B hB (X n) Z (hX n) hZ).trans
    apply sourceSignedCandidate_mono μ B hB (fun ω => |X n ω-Z ω|) (D n) ((hX n).sub hZ).abs (hD.1 n)
    exact hD.2.mono (fun ω h => (h.1 n).2.1)
  have hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => sourceSignedConditionalCandidate μ B hB (X n) (hX n) ω)
      atTop (𝓝 (sourceSignedConditionalCandidate μ B hB Z hZ ω)) := by
    filter_upwards [hCondD,ae_all_iff.mpr hError] with ω hc he
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hc).2 ε hε] with n hn
    simpa only [Real.dist_eq] using (he n).trans_lt hn
  have hDL1 := sourceConditionalTailError_L1_tendsto_zero (mΩ := mΩ) μ X Z Y hX hY hb hLimit
  have hRaw : Tendsto (fun n => ∫ ω, |X n ω-Z ω| ∂μ) atTop (𝓝 0) := by
    have hn (n : ℕ) : 0 ≤ ∫ ω, |X n ω-Z ω| ∂μ := integral_nonneg (fun _ => abs_nonneg _)
    have hb (n : ℕ) : (∫ ω, |X n ω-Z ω| ∂μ) ≤ ∫ ω, |sourceConditionalTailError X Z n ω| ∂μ := by
      apply integral_mono_ae ((hX n).sub hZ).abs (hD.1 n).abs
      exact hD.2.mono (fun ω h => by
        change |X n ω-Z ω| ≤ |sourceConditionalTailError X Z n ω|
        rw [abs_of_nonneg (h.1 n).1]
        exact (h.1 n).2.1)
    exact squeeze_zero hn hb hDL1
  have hRawLp : Tendsto (fun n => eLpNorm (fun ω => X n ω-Z ω) 1 μ) atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm (fun ω => X n ω-Z ω) 1 μ = ENNReal.ofReal (∫ ω, |X n ω-Z ω| ∂μ) := by
      change eLpNorm (X n-Z) 1 μ = _
      rw [eLpNorm_one_eq_lintegral_enorm ((hX n).sub hZ).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm ((hX n).sub hZ)]
      simp only [Real.norm_eq_abs,Pi.sub_apply]
    simpa only [he,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRaw
  refine ⟨hZ,hAE,?_,?_⟩
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      exact (not_lt_bot ha).elim
    · intro b hb
      filter_upwards [(tendsto_order.mp hRawLp).2 b hb] with n hn
      exact (sourceSignedCandidate_eLpNorm_one_sub_le (mΩ := mΩ) μ B hB (X n) Z (hX n) hZ).trans_lt hn
  · exact squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _))
      (fun n => sourceSignedCandidate_integral_abs_sub_le (mΩ := mΩ) μ B hB (X n) Z (hX n) hZ) hRaw

end ProSto.Conditioning
