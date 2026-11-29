import ProSto.Poisson.PpsCharacterizationSourceConvolutionBridge
import ProSto.Poisson.PpsCharacterizationInfinitesimalEventBridge
import ProSto.Poisson.PpsCharacterizationSourceUniformRightQuotient

/-!
# Assemble the source hypotheses into the right marginal quotient

Source: `ch-poisson.tex:844–850, 895–910`. This is the process-facing assembly
of the two already formalized inputs: independent adjacent increments and
almost-surely monotone paths give the grouped convolution; property (iv)'s
uniform zero/one expansions give the `multiJumpSmall` residual. The quotient
argument then yields the uniform right difference quotient for every positive
count. The clamped auxiliary increment is used only to obtain measurability
without extending the process outside its source time domain `ℝ₊`; on the
relevant `t≥0, ε>0` set it is definitionally the actual increment.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Poisson

/-- Auxiliary extension of an increment to real parameters, defined by
clamping both times to `ℝ₊`. On the source domain `0≤t`, `0≤ε`, it is exactly
`N(t+ε)-N(t)`. -/
def ppsSourceClampedIncrement
    {Ω : Type*} (N : Ω → ℝ → ℕ) (t ε : ℝ) (ω : Ω) : ℕ :=
  N ω (max t 0 + max ε 0) - N ω (max t 0)

/-- Property (iv) for the source increment transfers to the clamped
measurable extension. Its time domain remains `t≥0` and its ε-filter is the
right neighborhood of zero, so the clamp has no effect on the hypotheses. -/
theorem pps_sourceIV_clampedIncrement
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → ℝ → ℕ) (rate : ℝ)
    (hIV : PpsIncrementFirstOrderBounds μ
      (fun t ε ω => N ω (t + ε) - N ω t) rate) :
    PpsIncrementFirstOrderBounds μ (ppsSourceClampedIncrement N) rate := by
  rcases hIV with ⟨hZero, hOne⟩
  refine ⟨?_, ?_⟩
  · intro η hη
    filter_upwards [hZero η hη, self_mem_nhdsWithin] with ε hSmall hε
    have hεpos : 0 < ε := by simpa using hε
    intro t ht
    have hDelta : ∀ ω,
        ppsSourceClampedIncrement N t ε ω = N ω (t + ε) - N ω t := by
      intro ω
      simp [ppsSourceClampedIncrement, max_eq_left ht, max_eq_left hεpos.le]
    simpa [ppsIncrementZeroProbability, ppsRealIncrementAtomProbability,
      hDelta] using hSmall t ht
  · intro η hη
    filter_upwards [hOne η hη, self_mem_nhdsWithin] with ε hSmall hε
    have hεpos : 0 < ε := by simpa using hε
    intro t ht
    have hDelta : ∀ ω,
        ppsSourceClampedIncrement N t ε ω = N ω (t + ε) - N ω t := by
      intro ω
      simp [ppsSourceClampedIncrement, max_eq_left ht, max_eq_left hεpos.le]
    simpa [ppsIncrementOneProbability, ppsRealIncrementAtomProbability,
      hDelta] using hSmall t ht

/-- Measurability of the clamped increment follows from the process random
variables at nonnegative times; no negative-time measurability is required. -/
theorem measurable_ppsSourceClampedIncrement
    {Ω : Type*} [MeasurableSpace Ω]
    (N : Ω → ℝ → ℕ)
    (hNmeas : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t)) :
    ∀ t ε, Measurable (fun ω => ppsSourceClampedIncrement N t ε ω) := by
  intro t ε
  have ht : 0 ≤ max t 0 := le_max_right _ _
  have hnext : 0 ≤ max t 0 + max ε 0 := add_nonneg ht (le_max_right _ _)
  have hN₀ := hNmeas (max t 0) ht
  have hN₁ := hNmeas (max t 0 + max ε 0) hnext
  change Measurable (fun ω => N ω (max t 0 + max ε 0) - N ω (max t 0))
  fun_prop

/-- The source hypotheses and property (iv) imply the exact uniform right
quotient for every positive count. This closes, for `m≥1`, the composition
of the pathwise convolution and the uniform multi-jump estimate with the
analytic quotient lemma. -/
theorem pps_process_positive_count_right_quotient
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (m : ℕ) (hm : 0 < m)
    (hNmeas : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hNzero : ∀ᵐ ω ∂μ, N ω 0 = 0)
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ s u : ℝ, 0 ≤ s → s ≤ u → N ω s ≤ N ω u)
    (hIndependentAdjacent : PpsIndependentAdjacentIncrements μ N)
    (hIV : PpsIncrementFirstOrderBounds μ
      (fun t ε ω => N ω (t + ε) - N ω t) rate) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |((ppsRealCountAtomProbability μ N (t + ε) m -
              ppsRealCountAtomProbability μ N t m) / ε) -
            (-rate * ppsRealCountAtomProbability μ N t m +
              rate * ppsRealCountAtomProbability μ N t (m - 1))| < η := by
  let delta : ℝ → ℝ → Ω → ℕ := fun t ε ω => N ω (t + ε) - N ω t
  let deltaClamp : ℝ → ℝ → Ω → ℕ := ppsSourceClampedIncrement N
  let p : ℝ → ℕ → ℝ := ppsRealCountAtomProbability μ N
  let qZero : ℝ → ℝ → ℝ := fun t ε =>
    ppsRealIncrementAtomProbability μ delta t ε 0
  let qOne : ℝ → ℝ → ℝ := fun t ε =>
    ppsRealIncrementAtomProbability μ delta t ε 1
  let zeroError : ℝ → ℝ → ℝ := fun t ε => qZero t ε - (1 - rate * ε)
  let oneError : ℝ → ℝ → ℝ := fun t ε => qOne t ε - rate * ε
  let multiRemainder : ℝ → ℝ → ℝ := fun t ε =>
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
      ppsRealIncrementAtomProbability μ delta t ε k * p t (m - k)
  have hProbability : ∀ t : ℝ, 0 ≤ t → ∀ j,
      0 ≤ p t j ∧ p t j ≤ 1 := by
    intro t ht j
    dsimp [p, ppsRealCountAtomProbability]
    constructor
    · exact ENNReal.toReal_nonneg
    · have hle : μ {ω | N ω t = j} ≤ μ Set.univ :=
        measure_mono (Set.subset_univ _)
      have hreal := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hle
      simpa [measure_univ] using hreal
  have hDeltaClampMeas : ∀ t ε, Measurable (deltaClamp t ε) := by
    simpa [deltaClamp] using measurable_ppsSourceClampedIncrement N hNmeas
  have hZeroUniform : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t → |zeroError t ε / ε| < η := by
    intro η hη
    rcases hIV with ⟨hZero, _⟩
    have h := hZero η hη
    filter_upwards [h, self_mem_nhdsWithin] with ε hε hεmem
    have hεpos : 0 < ε := by simpa using hεmem
    intro t ht
    simpa [zeroError, qZero, ppsIncrementZeroProbability,
      ppsRealIncrementAtomProbability] using hε t ht
  have hOneUniform : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t → |oneError t ε / ε| < η := by
    intro η hη
    rcases hIV with ⟨_, hOne⟩
    have h := hOne η hη
    filter_upwards [h, self_mem_nhdsWithin] with ε hε hεmem
    have hεpos : 0 < ε := by simpa using hεmem
    intro t ht
    simpa [oneError, qOne, ppsIncrementOneProbability,
      ppsRealIncrementAtomProbability] using hε t ht
  have hQZero : ∀ t ε, qZero t ε = 1 - rate * ε + zeroError t ε := by
    intro t ε
    simp [zeroError, qZero]
  have hQOne : ∀ t ε, qOne t ε = rate * ε + oneError t ε := by
    intro t ε
    simp [oneError, qOne]
  have hGrouped : ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      p (t + ε) m = qZero t ε * p t m + qOne t ε * p t (m - 1) +
        multiRemainder t ε := by
    intro t ε ht hε
    have h := pps_process_grouped_convolution_of_source_hypotheses
      μ N hNmeas hNzero hMonotone hIndependentAdjacent t ε ht hε m hm
    simpa [p, qZero, qOne, multiRemainder, delta] using h
  have hMulti : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t → |multiRemainder t ε / ε| < η := by
    intro η hη
    have hIVClamp := pps_sourceIV_clampedIncrement μ N rate hIV
    have hTailEvent : ∀ η : ℝ, 0 < η →
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ∀ t : ℝ, 0 ≤ t → |(μ {ω | 2 ≤ deltaClamp t ε ω}).toReal / ε| < η := by
      intro η hη
      simpa [ppsIncrementMultiProbability] using
        pps_multi_jump_event_uniform_littleO_of_property_iv
          μ deltaClamp rate hDeltaClampMeas hIVClamp η hη
    have hResidual := pps_grouped_residual_uniform_littleO_of_multi_jump_event
      μ N deltaClamp m hDeltaClampMeas hProbability hTailEvent
    filter_upwards [hResidual η hη, self_mem_nhdsWithin] with ε hε hεmem
    have hεpos : 0 < ε := by simpa using hεmem
    intro t ht
    have hEq (ω : Ω) : ppsSourceClampedIncrement N t ε ω = delta t ε ω := by
      dsimp [ppsSourceClampedIncrement, delta]
      rw [max_eq_left ht, max_eq_left hεpos.le]
    have hAtomEq (k : ℕ) :
        ppsRealIncrementAtomProbability μ deltaClamp t ε k =
          ppsRealIncrementAtomProbability μ delta t ε k := by
      unfold ppsRealIncrementAtomProbability
      congr 1
      apply measure_congr
      apply Filter.Eventually.of_forall
      intro ω
      simp only [Set.mem_ofPred_eq]
      rw [show deltaClamp t ε ω = delta t ε ω by exact hEq ω]
    simpa [multiRemainder, p, ppsRealCountAtomProbability, hAtomEq] using hε t ht
  exact pps_source_uniform_right_quotient_positive
    rate m hm p qZero qOne zeroError oneError multiRemainder
    hProbability hQZero hQOne hZeroUniform hOneUniform hGrouped hMulti

end ProSto.Poisson
