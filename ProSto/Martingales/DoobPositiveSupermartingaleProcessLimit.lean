import ProSto.Martingales.DoobPositiveSupermartingaleIncreasingPartLimit

/-!
# Convergence of the positive submartingale in `doobsurmartpos`

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1807–1808.
Combining the almost-sure limits of the martingale and increasing components
with the source decomposition gives `Y_n → Y₀+M∞+A∞` almost surely. Since each
`Y_n` lies in `[0,1]`, closedness of that interval gives the same bound for
its limit.

The Doob decomposition and its hypotheses remain explicit. The inverse
transform and the final convergence/Fatou statements for `X` are not included.
-/

open Filter MeasureTheory
open scoped Topology

namespace ProSto.Martingales

/-- The source's limit of `Y`, using the `Lp` representative of `M∞` and the
real representative of the finite-a.e. increasing-part limit. -/
noncomputable def doobPositiveYInfinity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Y A : ℕ → Ω → ℝ)
    (Mlim : Lp ℝ 2 μ) : Ω → ℝ :=
  fun ω => Y 0 ω + (Mlim : Ω → ℝ) ω +
    (doobPositiveAInfinity A ω).toReal

/-- The source's pathwise convergence of `Y` and its limiting range. -/
theorem doobPositiveSupermartingale_process_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y M A : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hAadapted : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)))
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYadapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ k ω, A k ω ≤ A (k + 1) ω)
    (hYrange : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ 1) :
    ∃ Mlim : Lp ℝ 2 μ,
      ∀ᵐ ω ∂μ,
        Tendsto (fun n => Y n ω) atTop
          (𝓝 (doobPositiveYInfinity Y A Mlim ω)) ∧
        0 ≤ doobPositiveYInfinity Y A Mlim ω ∧
        doobPositiveYInfinity Y A Mlim ω ≤ 1 := by
  obtain ⟨Mlim, _hL2, hMPath⟩ :=
    doobPositiveSupermartingale_martingalePart_converges
      ℱ Y M A hM hAadapted hDecomp hYadapted hA0 hAmono hYrange
  obtain ⟨_hExpectation, hAPath, _hAIntegrable, _hAExpectation⟩ :=
    doobPositiveSupermartingale_increasingPart_converges
      ℱ Y M A hM hM0 hAadapted hDecomp hYadapted hA0 hAmono hYrange
  let Ylim := doobPositiveYInfinity Y A Mlim
  have hYPath : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Ylim ω)) := by
    filter_upwards [hMPath, hAPath] with ω hMω hAω
    have hSum : Tendsto (fun n => Y 0 ω + M n ω + A n ω) atTop
        (𝓝 (Ylim ω)) := by
      dsimp [Ylim, doobPositiveYInfinity]
      exact (tendsto_const_nhds.add hMω).add hAω
    exact hSum.congr' (Filter.Eventually.of_forall fun n => (hDecomp n ω).symm)
  have hYlimitRange : ∀ᵐ ω ∂μ, Ylim ω ∈ Set.Icc 0 1 := by
    filter_upwards [hYPath] with ω hω
    exact isClosed_Icc.mem_of_tendsto hω
      (Filter.Eventually.of_forall fun n => hYrange n ω)
  refine ⟨Mlim, ?_⟩
  filter_upwards [hYPath, hYlimitRange] with ω hω ⟨hlo, hhi⟩
  exact ⟨hω, hlo, hhi⟩

end ProSto.Martingales
