import ProSto.Brownian.TimeInversionGaussianCovariance

/-!
# Path continuity for Brownian time inversion

Source: `ch-brownien.tex`, proof of Corollary `bmt`, lines 957–959. Away from
zero, continuity follows by composing a continuous Brownian path with the
reciprocal map and multiplying by time. At zero, the source substitutes
`u = 1/t` and invokes its Brownian strong law `B_u/u → 0`. The latter is kept
as an explicit almost-sure interface here; this module does not claim to prove
the MBSLLN theorem.
-/

open MeasureTheory ProbabilityTheory Filter
open Topology
open scoped NNReal

namespace ProSto.Brownian

/-- For a fixed path satisfying the source's strong-law limit, time inversion
is continuous at zero. -/
theorem timeInvertedPath_continuousAt_zero_of_ratio_tendsto
    {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hRatio : Tendsto (fun u : ℝ≥0 => B u ω / (u : ℝ)) atTop (𝓝 0)) :
    ContinuousAt (timeInvertedPath B · ω) 0 := by
  have hRecip := hRatio.comp tendsto_inv_nhdsGT_zero
  have hRewrite :
      (fun t : ℝ≥0 => timeInvertedPath B t ω) =ᶠ[𝓝[>] (0 : ℝ≥0)]
        fun t => B (t⁻¹) ω / ((t⁻¹ : ℝ≥0) : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have htne : (t : ℝ) ≠ 0 := by exact_mod_cast htpos.ne'
    change (t : ℝ) * B (t⁻¹) ω = B (t⁻¹) ω / ((t⁻¹ : ℝ≥0) : ℝ)
    rw [NNReal.coe_inv]
    field_simp
  have hRight : Tendsto (fun t : ℝ≥0 => timeInvertedPath B t ω)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (0 : ℝ)) := by
    exact hRecip.congr' hRewrite.symm
  have hFull : Tendsto (fun t : ℝ≥0 => timeInvertedPath B t ω)
      (𝓝 (0 : ℝ≥0)) (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0),
        dist (timeInvertedPath B t ω) 0 < ε :=
      hRight.eventually (Metric.ball_mem_nhds 0 hε)
    obtain ⟨δ, hδ, hball⟩ :=
      (Metric.nhdsWithin_basis_ball.eventually_iff).mp hevent
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ≥0) hδ] with t ht
    by_cases ht0 : t = 0
    · simp [timeInvertedPath, ht0, hε]
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      exact hball ⟨ht, Set.mem_Ioi.mpr htpos⟩
  change Tendsto (timeInvertedPath B · ω) (𝓝 (0 : ℝ≥0))
    (𝓝 (timeInvertedPath B 0 ω))
  simpa [timeInvertedPath] using hFull

/-- If a Brownian path is continuous, the inverted path is continuous at every
strictly positive time by ordinary composition on `(0,∞)`. -/
theorem timeInvertedPath_continuousAt_pos
    {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hPath : Continuous (B · ω)) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousAt (timeInvertedPath B · ω) t := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hInv : ContinuousAt (fun u : ℝ≥0 => u⁻¹) t := continuousAt_inv₀ htne
  have hBAtInv : ContinuousAt (B · ω) (t⁻¹) := hPath.continuousAt
  have hBInv : ContinuousAt (fun u : ℝ≥0 => B (u⁻¹) ω) t :=
    hBAtInv.comp hInv
  change ContinuousAt (fun u : ℝ≥0 => (u : ℝ) * B (u⁻¹) ω) t
  exact continuous_subtype_val.continuousAt.mul hBInv

/-- The pathwise continuity step in the source proof of `bmt`, under the
almost-sure strong-law conclusion used there. -/
theorem timeInvertedPath_continuous_ae
    {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hContinuous : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hRatio : ∀ᵐ ω ∂P,
      Tendsto (fun u : ℝ≥0 => B u ω / (u : ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Continuous (timeInvertedPath B · ω) := by
  filter_upwards [hContinuous, hRatio] with ω hPath hSlope
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    exact timeInvertedPath_continuousAt_zero_of_ratio_tendsto B ω hSlope
  · exact timeInvertedPath_continuousAt_pos B ω hPath (pos_iff_ne_zero.mpr ht)

/-- Conditional assembly of the Brownian time-inversion corollary: the
Gaussian/covariance part is the previous audited module, and path continuity
is supplied by exactly the source's MBSLLN limit interface. -/
theorem timeInverted_isBrownianReal_of_ae_ratio_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsBrownianReal B P)
    (hRatio : ∀ᵐ ω ∂P,
      Tendsto (fun u : ℝ≥0 => B u ω / (u : ℝ)) atTop (𝓝 0)) :
    IsBrownianReal (timeInvertedPath B) P := by
  refine ⟨timeInverted_isPreBrownianReal hB.toIsPreBrownianReal, ?_⟩
  exact timeInvertedPath_continuous_ae B hB.cont hRatio

end ProSto.Brownian
