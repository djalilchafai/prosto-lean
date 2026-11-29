import ProSto.Conditioning.SourceSignedConditionalNormBounds
import ProSto.Basics.CVduiSourceTheorem
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Source UI exercise, ch-conditionnement.tex478–479: original convergence
in probability and the actual source tail-integral UI criterion imply L1
convergence of actual conditional means. All input/limit integrability is
derived; AE measurable versions retain arbitrary original Ω, without
completeness or raw measurability premises. No output convergence is input. -/
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

theorem sourceUniformIntegrable_congr_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X V : ℕ → Ω → ℝ)
    (he : ∀ n, X n =ᵐ[μ] V n) :
    ProSto.Basics.IsUniformlyIntegrable μ (fun n ω => ‖X n ω‖₊) ↔
      ProSto.Basics.IsUniformlyIntegrable μ (fun n ω => ‖V n ω‖₊) := by
  have htail (n : ℕ) (R : ℝ≥0) :
      ProSto.Basics.uiTail μ (fun ω => ‖X n ω‖₊) R =
        ProSto.Basics.uiTail μ (fun ω => ‖V n ω‖₊) R := by
    apply lintegral_congr_ae
    filter_upwards [he n] with ω hω
    simp only [hω]
  constructor
  · intro h ε hε
    obtain ⟨R,hR⟩ := h ε hε
    exact ⟨R,fun n => (htail n R) ▸ hR n⟩
  · intro h ε hε
    obtain ⟨R,hR⟩ := h ε hε
    exact ⟨R,fun n => (htail n R).symm ▸ hR n⟩

theorem sourceSignedCandidate_uniform_integrable_convergence
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hXm : ∀ n, AEStronglyMeasurable (X n) μ)
    (hProb : TendstoInMeasure μ X atTop Z)
    (hUI : ProSto.Basics.IsUniformlyIntegrable μ (fun n ω => ‖X n ω‖₊))
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    ∃ hX : ∀ n, Integrable (X n) μ, ∃ hZ : Integrable Z μ,
      Tendsto (fun n => eLpNorm (fun ω => sourceSignedConditionalCandidate μ B hB (X n) (hX n) ω-
        sourceSignedConditionalCandidate μ B hB Z hZ ω) 1 μ) atTop (𝓝 0) := by
  let : MeasurableSpace Ω := mΩ
  let V (n : ℕ) := (hXm n).mk (X n)
  have hVm (n : ℕ) : Measurable (V n) := (hXm n).stronglyMeasurable_mk.measurable
  have he (n : ℕ) : X n =ᵐ[μ] V n := (hXm n).ae_eq_mk
  have hU := (sourceUniformIntegrable_congr_ae μ X V he).mp hUI
  obtain ⟨C,hC,hCb⟩ := ((ProSto.Basics.uniformAbsoluteContinuity_iff_source_tails μ
    (fun n ω => ‖V n ω‖₊) (fun n => measurable_nnnorm.comp (hVm n))).mpr hU).1
  have hV (n : ℕ) : Integrable (V n) μ := by
    refine ⟨(hVm n).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [enorm_eq_nnnorm] using (hCb n).trans_lt hC
  have hZm : AEStronglyMeasurable Z μ := hProb.aestronglyMeasurable hXm
  let W := hZm.mk Z
  have hWm : Measurable W := hZm.stronglyMeasurable_mk.measurable
  have heZ : Z =ᵐ[μ] W := hZm.ae_eq_mk
  have hpV : TendstoInMeasure μ V atTop W := hProb.congr he heZ
  have hpV' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ |V n ω-W ω|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp hpV
  obtain ⟨hW,hLp⟩ := (ProSto.Basics.cvdui_source_L1 μ V hVm W hWm hV).mpr ⟨hpV',hU⟩
  have hX (n : ℕ) : Integrable (X n) μ := (hV n).congr (he n).symm
  have hZ : Integrable Z μ := hW.congr heZ.symm
  have hNorm (n : ℕ) : eLpNorm (fun ω => X n ω-Z ω) 1 μ = eLpNorm (V n-W) 1 μ :=
    eLpNorm_congr_ae ((he n).sub heZ)
  have hRaw : Tendsto (fun n => eLpNorm (fun ω => X n ω-Z ω) 1 μ) atTop (𝓝 0) := by
    simpa only [hNorm] using hLp
  refine ⟨hX,hZ,?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_bot ha).elim
  · intro b hb
    filter_upwards [(tendsto_order.mp hRaw).2 b hb] with n hn
    exact (sourceSignedCandidate_eLpNorm_one_sub_le μ B hB (X n) Z (hX n) hZ).trans_lt hn

end ProSto.Conditioning
