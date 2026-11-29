import ProSto.Conditioning.SourcePositiveConditionalBasicProperties

/-! Generic conditional MCT, ch-conditionnement.tex444–452. Follows the printed
proof: increasing conditional means, MCT on every subtribu event, and source
weak uniqueness. Arbitrary positive extended inputs, not only X∧n. -/
open MeasureTheory Filter
open scoped ENNReal Topology
namespace ProSto.Conditioning

theorem sourcePositiveCandidate_iSup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ n, Measurable[mΩ] (X n)) (hMono : ∀ n, X n ≤ᵐ[μ] X (n+1)) :
    (fun ω => ⨆ n, sourcePositiveConditionalCandidate μ B hB (X n) (hX n) ω) =ᵐ[μ]
      sourcePositiveConditionalCandidate μ B hB (fun ω => ⨆ n, X n ω) (Measurable.iSup hX) := by
  let Y n := sourcePositiveConditionalCandidate μ B hB (X n) (hX n)
  have hY n : Measurable[B] (Y n) := sourcePositiveCandidate_measurable μ B hB (X n) (hX n)
  have hYm n : Y n ≤ᵐ[μ] Y (n+1) := sourcePositiveCandidate_mono μ B hB _ _ _ _ (hMono n)
  apply sourcePositiveConditional_unique μ B hB (fun ω => ⨆ n, X n ω) _ _
    (Measurable.iSup hY) (sourcePositiveCandidate_measurable μ B hB _ _)
  · intro A hA
    calc
      ∫⁻ ω in A, ⨆ n, Y n ω ∂μ = ⨆ n, ∫⁻ ω in A, Y n ω ∂μ :=
        lintegral_iSup_ae (fun n => (hY n).mono hB le_rfl)
          (fun n => ae_restrict_of_ae (hYm n))
      _ = ⨆ n, ∫⁻ ω in A, X n ω ∂μ := iSup_congr fun n =>
        sourcePositiveCandidate_setLIntegral_eq μ B hB (X n) (hX n) A hA
      _ = ∫⁻ ω in A, ⨆ n, X n ω ∂μ :=
        (lintegral_iSup_ae hX (fun n => ae_restrict_of_ae (hMono n))).symm
  · exact sourcePositiveCandidate_setLIntegral_eq μ B hB _ _

theorem sourcePositiveCandidate_monotone_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : ℕ → Ω → ℝ≥0∞) (Z : Ω → ℝ≥0∞)
    (hX : ∀ n, Measurable[mΩ] (X n)) (hZ : Measurable[mΩ] Z)
    (hMono : ∀ n, X n ≤ᵐ[μ] X (n+1))
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    ∀ᵐ ω ∂μ,
      Monotone (fun n => sourcePositiveConditionalCandidate μ B hB (X n) (hX n) ω) ∧
      Tendsto (fun n => sourcePositiveConditionalCandidate μ B hB (X n) (hX n) ω) atTop
        (𝓝 (sourcePositiveConditionalCandidate μ B hB Z hZ ω)) := by
  have hs : (fun ω => ⨆ n, X n ω) =ᵐ[μ] Z := by
    filter_upwards [ae_all_iff.mpr hMono,hLim] with ω hm hl
    exact tendsto_nhds_unique (tendsto_atTop_iSup (monotone_nat_of_le_succ hm)) hl
  have hc := (sourcePositiveCandidate_iSup μ B hB X hX hMono).trans
    (sourcePositiveCandidate_congr_ae μ B hB _ Z (Measurable.iSup hX) hZ hs)
  have hm n := sourcePositiveCandidate_mono μ B hB (X n) (X (n+1)) (hX n) (hX (n+1)) (hMono n)
  filter_upwards [ae_all_iff.mpr hm,hc] with ω hm hc
  have hmon := monotone_nat_of_le_succ hm
  exact ⟨hmon, hc ▸ tendsto_atTop_iSup hmon⟩

end ProSto.Conditioning
