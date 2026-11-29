import ProSto.Martingales.ReverseMartingaleSourceFatou
import ProSto.Martingales.DoobAlmostSureL1UniformIntegrability

/-! Full original reverse-martingale convergence theorem `cvmarenv`,
ch-martingales.tex:2551–2590. The finite-horizon negative reversal and the
source Doob inequality give finite rational crossing counts. Source mondes
then gives an extended limit, and the original L¹ bound and Fatou make it
real and integrable. Iterated conditioning supplies source Vallée–Poussin UI;
the earlier general UI convergence criterion gives L¹ convergence. -/
open MeasureTheory Filter
open scoped Topology
namespace ProSto.Martingales

/-- The source proof's closed representation and UI, and its full AE/L¹
convergence conclusion, from precisely the reverse-martingale definition. -/
theorem SourceReverseMartingale.source_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) :
    (∀ n, μ[X 0 | G n] =ᵐ[μ] X n) ∧ UniformIntegrable X 1 μ ∧
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (X n-L) 1 μ) atTop (𝓝 0) ∧
      (∫ ω, ‖L ω‖ ∂μ) ≤ ∫ ω, ‖X 0 ω‖ ∂μ := by
  obtain ⟨L,hL,hAE,hBound⟩ := hX.real_integrable_limit
  have hL1 := (tendsto_L1_iff_uniformIntegrable_of_ae_tendsto X L
    (fun n => memLp_one_iff_integrable.mpr (hX.integrable n))
    (memLp_one_iff_integrable.mpr hL) hAE).mpr hX.uniformIntegrable
  exact ⟨hX.closed,hX.uniformIntegrable,L,hL,hAE,hL1,hBound⟩

/-- The exact original `cvmarenv` statement, with the reverse-martingale
hypotheses written out rather than replaced by any target conclusion. -/
theorem cvmarenv_source
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → MeasurableSpace Ω) (hG : Antitone G) (hGle : ∀ n, G n ≤ mΩ)
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, StronglyMeasurable[G n] (X n))
    (hInt : ∀ n, Integrable (X n) μ)
    (hStep : ∀ n, μ[X n | G (n+1)] =ᵐ[μ] X (n+1)) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (X n-L) 1 μ) atTop (𝓝 0) := by
  have hX : SourceReverseMartingale G X μ := ⟨hG,hGle,hMeas,hInt,hStep⟩
  obtain ⟨_,_,L,hL,hAE,hL1,_⟩ := hX.source_convergence
  exact ⟨L,hL,hAE,hL1⟩

end ProSto.Martingales
