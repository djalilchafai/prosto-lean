import ProSto.Poisson.PpsCharacterizationConvolutionGrouping
import ProSto.Poisson.PpsCharacterizationMultiJumpRemainder

/-!
# Bound the grouped convolution remainder by the multi-jump event

Source: `ch-poisson.tex:899–904`, implication (iv)⇒(iii). After grouping
the finite convolution, each remaining term is a probability of one increment
atom times a count probability. Since the latter is at most one, the finite
remainder is bounded by the probability of the event `ΔN≥2`. The final theorem
transfers a uniform little-o estimate for that event to the grouped remainder,
which is the `multiJumpSmall` input needed by the quotient calculation.
-/

open MeasureTheory
open Filter Topology
open scoped ENNReal

namespace ProSto.Poisson

/-- The finite sum of increment-atom probabilities for `2≤k≤m` is bounded by
the probability that the increment is at least two. The proof realizes the
finite sum as the mass of a disjoint union of exact-count events. -/
theorem real_sum_increment_atoms_le_multi_jump_event
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (delta : Ω → ℕ) (hDelta : Measurable delta) (m : ℕ) :
    (∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
      (μ {ω | delta ω = k}).toReal) ≤
      (μ {ω | 2 ≤ delta ω}).toReal := by
  classical
  let S := (Finset.range (m + 1)).filter (fun k : ℕ => 2 ≤ k)
  let A : ℕ → Set Ω := fun k => {ω | delta ω = k}
  have hAmeas (k : ℕ) : MeasurableSet (A k) := by
    dsimp [A]
    exact measurableSet_eq_fun hDelta measurable_const
  have hDisjoint : Set.PairwiseDisjoint (↑S) A := by
    intro k hk l hl hne
    apply Set.disjoint_left.mpr
    intro ω hωk hωl
    exact hne (hωk.symm.trans hωl)
  have hUnionSubset : (⋃ k ∈ S, A k) ⊆ {ω | 2 ≤ delta ω} := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    rcases hω with ⟨k, hk, hωk⟩
    have hkTwo : 2 ≤ k := (Finset.mem_filter.mp hk).2
    exact hkTwo.trans_eq hωk.symm
  have hUnionMeas : MeasurableSet (⋃ k ∈ S, A k) := by
    exact (Finset.measurableSet_biUnion S (fun k hk => hAmeas k))
  have hUnionMass : μ (⋃ k ∈ S, A k) = ∑ k ∈ S, μ (A k) := by
    rw [measure_biUnion_finset hDisjoint (by intro k hk; exact hAmeas k)]
  have hENN : (∑ k ∈ S, μ (A k)).toReal ≤ (μ {ω | 2 ≤ delta ω}).toReal := by
    apply ENNReal.toReal_mono (measure_ne_top μ {ω | 2 ≤ delta ω})
    calc
      ∑ k ∈ S, μ (A k) = μ (⋃ k ∈ S, A k) := hUnionMass.symm
      _ ≤ μ {ω | 2 ≤ delta ω} := measure_mono hUnionSubset
  have hToRealSum : (∑ k ∈ S, μ (A k)).toReal =
      ∑ k ∈ S, (μ (A k)).toReal := by
    rw [ENNReal.toReal_sum (fun k hk => measure_ne_top μ (A k))]
  rw [hToRealSum] at hENN
  simpa [S, A] using hENN

/-- The residual in the source's grouped convolution is nonnegative and no
larger than the probability of at least two jumps. The factors are real atom
probabilities; their bounds in `[0,1]` are explicit hypotheses. -/
theorem pps_grouped_residual_le_multi_jump_event
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (t ε : ℝ) (m : ℕ)
    (hDelta : Measurable (delta t ε))
    (hCountProbability : ∀ j, 0 ≤ ppsRealCountAtomProbability μ N t j ∧
      ppsRealCountAtomProbability μ N t j ≤ 1) :
    0 ≤
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
          ppsRealIncrementAtomProbability μ delta t ε k *
            ppsRealCountAtomProbability μ N t (m - k) ∧
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
          ppsRealIncrementAtomProbability μ delta t ε k *
            ppsRealCountAtomProbability μ N t (m - k)) ≤
        (μ {ω | 2 ≤ delta t ε ω}).toReal := by
  classical
  let S := (Finset.range (m + 1)).filter (fun k : ℕ => 2 ≤ k)
  have hAtomNonneg (k : ℕ) :
      0 ≤ ppsRealIncrementAtomProbability μ delta t ε k :=
    ENNReal.toReal_nonneg
  have hTermLe (k : ℕ) :
      ppsRealIncrementAtomProbability μ delta t ε k *
          ppsRealCountAtomProbability μ N t (m - k) ≤
        ppsRealIncrementAtomProbability μ delta t ε k := by
    exact mul_le_of_le_one_right (hAtomNonneg k)
      (hCountProbability (m - k)).2
  constructor
  · apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (hAtomNonneg k) (hCountProbability (m - k)).1
  · calc
      (∑ k ∈ S,
          ppsRealIncrementAtomProbability μ delta t ε k *
            ppsRealCountAtomProbability μ N t (m - k)) ≤
        ∑ k ∈ S, ppsRealIncrementAtomProbability μ delta t ε k := by
          apply Finset.sum_le_sum
          intro k hk
          exact hTermLe k
      _ ≤ (μ {ω | 2 ≤ delta t ε ω}).toReal := by
          simpa [S, ppsRealIncrementAtomProbability] using
            real_sum_increment_atoms_le_multi_jump_event μ (delta t ε)
              hDelta m

/-- Uniform `o(ε)` for the aggregate multi-jump event transfers to the finite
convolution residual. This is the concrete derivation of the
`multiJumpSmall` hypothesis used in `pps_source_uniform_right_quotient_positive`.
-/
theorem pps_grouped_residual_uniform_littleO_of_multi_jump_event
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (m : ℕ)
    (hDelta : ∀ t ε, Measurable (delta t ε))
    (hCountProbability : ∀ t : ℝ, 0 ≤ t → ∀ j,
      0 ≤ ppsRealCountAtomProbability μ N t j ∧
        ppsRealCountAtomProbability μ N t j ≤ 1)
    (hTailSmall : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |(μ {ω | 2 ≤ delta t ε ω}).toReal / ε| < η) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
              ppsRealIncrementAtomProbability μ delta t ε k *
                ppsRealCountAtomProbability μ N t (m - k)) / ε| < η := by
  intro η hη
  filter_upwards [hTailSmall η hη, self_mem_nhdsWithin] with ε hTail hε
  have hεpos : 0 < ε := by simpa using hε
  intro t ht
  have hBound := pps_grouped_residual_le_multi_jump_event μ N delta t ε m
    (hDelta t ε) (hCountProbability t ht)
  have hResidualNonneg := hBound.1
  have hTailNonneg : 0 ≤ (μ {ω | 2 ≤ delta t ε ω}).toReal / ε :=
    div_nonneg ENNReal.toReal_nonneg (le_of_lt hεpos)
  have hResidualLe :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
          ppsRealIncrementAtomProbability μ delta t ε k *
            ppsRealCountAtomProbability μ N t (m - k)) / ε ≤
        (μ {ω | 2 ≤ delta t ε ω}).toReal / ε :=
    div_le_div_of_nonneg_right hBound.2 (le_of_lt hεpos)
  calc
    |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
        ppsRealIncrementAtomProbability μ delta t ε k *
          ppsRealCountAtomProbability μ N t (m - k)) / ε| =
        (∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
          ppsRealIncrementAtomProbability μ delta t ε k *
            ppsRealCountAtomProbability μ N t (m - k)) / ε :=
      abs_of_nonneg (div_nonneg hResidualNonneg (le_of_lt hεpos))
    _ ≤ (μ {ω | 2 ≤ delta t ε ω}).toReal / ε := hResidualLe
    _ = |(μ {ω | 2 ≤ delta t ε ω}).toReal / ε| := (abs_of_nonneg hTailNonneg).symm
    _ < η := hTail t ht

/-- The common remainders in the source's zero- and one-jump expansions give
the uniform `o(ε)` estimate for the actual event `ΔN≥2`. The probability
normalization is kept explicit, and the event identification is an input from
the process model. This is the event-level form of
`poisson_multi_jump_probability_littleO`, with its uniformity in the base time
made explicit. -/
theorem pps_multi_jump_event_uniform_littleO_of_common_remainders
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (delta : ℝ → ℝ → Ω → ℕ)
    (rate : ℝ) (zeroError oneError : ℝ → ℝ)
    (pZero pOne pMulti : ℝ → ℝ → ℝ)
    (hZeroExpansion :
      (fun ε : ℝ => zeroError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hOneExpansion :
      (fun ε : ℝ => oneError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hZero : ∀ t ε, pZero t ε = 1 - rate * ε + zeroError ε)
    (hOne : ∀ t ε, pOne t ε = rate * ε + oneError ε)
    (hNormalize : ∀ t ε, pZero t ε + pOne t ε + pMulti t ε = 1)
    (hTailEvent : ∀ t ε,
      pMulti t ε = (μ {ω | 2 ≤ delta t ε ω}).toReal) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, |(μ {ω | 2 ≤ delta t ε ω}).toReal / ε| < η := by
  intro η hη
  have hHalf : 0 < η / 2 := by linarith
  have hZeroRatio := hZeroExpansion.tendsto_div_nhds_zero
  have hOneRatio := hOneExpansion.tendsto_div_nhds_zero
  have hZeroSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |zeroError ε / ε| < η / 2 := by
    filter_upwards [hZeroRatio.eventually (Metric.ball_mem_nhds 0 hHalf),
      self_mem_nhdsWithin] with ε hε hεpos
    have hpos : 0 < ε := by simpa using hεpos
    calc
      |zeroError ε / ε| = |zeroError ε| / |ε| := abs_div _ _
      _ = |zeroError ε| / ε := by rw [abs_of_pos hpos]
      _ < η / 2 := by
        have h' : |zeroError ε| / |ε| < η / 2 := by
          simpa [Real.dist_eq] using hε
        rw [abs_of_pos hpos] at h'
        exact h'
  have hOneSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |oneError ε / ε| < η / 2 := by
    filter_upwards [hOneRatio.eventually (Metric.ball_mem_nhds 0 hHalf),
      self_mem_nhdsWithin] with ε hε hεpos
    have hpos : 0 < ε := by simpa using hεpos
    calc
      |oneError ε / ε| = |oneError ε| / |ε| := abs_div _ _
      _ = |oneError ε| / ε := by rw [abs_of_pos hpos]
      _ < η / 2 := by
        have h' : |oneError ε| / |ε| < η / 2 := by
          simpa [Real.dist_eq] using hε
        rw [abs_of_pos hpos] at h'
        exact h'
  filter_upwards [hZeroSmall, hOneSmall, self_mem_nhdsWithin] with ε hZ hO hε
  have hεpos : 0 < ε := by simpa using hε
  intro t
  have hNorm := hNormalize t ε
  rw [hZero t ε, hOne t ε] at hNorm
  have hTailEq : (μ {ω | 2 ≤ delta t ε ω}).toReal =
      -(zeroError ε + oneError ε) := by
    rw [← hTailEvent t ε]
    linarith
  rw [hTailEq]
  have hRewrite :
      -(zeroError ε + oneError ε) / ε =
        -((zeroError ε / ε) + (oneError ε / ε)) := by
    field_simp [ne_of_gt hεpos]
  rw [hRewrite]
  calc
    abs (-((zeroError ε / ε) + (oneError ε / ε))) ≤
        |zeroError ε / ε| + |oneError ε / ε| := by
          calc
            abs (-((zeroError ε / ε) + (oneError ε / ε))) =
                abs ((zeroError ε / ε) + (oneError ε / ε)) := abs_neg _
            _ ≤ |zeroError ε / ε| + |oneError ε / ε| := abs_add_le _ _
    _ < η := by linarith

/-- Source-facing bridge from the zero/one expansions and probability
normalization to the `multiJumpSmall` residual premise of the right quotient.
It combines the event bound for the finite convolution with the common
remainder estimate for `P(ΔN≥2)`. -/
theorem pps_grouped_residual_uniform_littleO_of_common_remainders
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (m : ℕ) (rate : ℝ) (zeroError oneError : ℝ → ℝ)
    (pZero pOne pMulti : ℝ → ℝ → ℝ)
    (hDelta : ∀ t ε, Measurable (delta t ε))
    (hCountProbability : ∀ t : ℝ, 0 ≤ t → ∀ j,
      0 ≤ ppsRealCountAtomProbability μ N t j ∧
        ppsRealCountAtomProbability μ N t j ≤ 1)
    (hZeroExpansion :
      (fun ε : ℝ => zeroError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hOneExpansion :
      (fun ε : ℝ => oneError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hZero : ∀ t ε, pZero t ε = 1 - rate * ε + zeroError ε)
    (hOne : ∀ t ε, pOne t ε = rate * ε + oneError ε)
    (hNormalize : ∀ t ε, pZero t ε + pOne t ε + pMulti t ε = 1)
    (hTailEvent : ∀ t ε,
      pMulti t ε = (μ {ω | 2 ≤ delta t ε ω}).toReal) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
              ppsRealIncrementAtomProbability μ delta t ε k *
                ppsRealCountAtomProbability μ N t (m - k)) / ε| < η := by
  apply pps_grouped_residual_uniform_littleO_of_multi_jump_event
    μ N delta m hDelta hCountProbability
  intro η hη
  have hEventSmall := pps_multi_jump_event_uniform_littleO_of_common_remainders
    μ delta rate zeroError oneError pZero pOne pMulti
    hZeroExpansion hOneExpansion hZero hOne hNormalize hTailEvent η hη
  filter_upwards [hEventSmall] with ε hε
  intro t ht
  exact hε t

end ProSto.Poisson
