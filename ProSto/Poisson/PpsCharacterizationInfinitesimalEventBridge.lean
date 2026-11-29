import ProSto.Poisson.PpsCharacterizationResidualBoundByMultiJumpTail

/-!
# Read the infinitesimal hypothesis on actual increment events

Source: `ch-poisson.tex:844–850, 895–904`. Property (iv) is stated for the
actual increment `N_(t+ε)-N_t`: its zero- and one-count probabilities have
uniform first-order expansions. This module names those probabilities, proves
that the events `{ΔN=0}`, `{ΔN=1}`, and `{ΔN≥2}` partition the sample space, and
uses the exact uniform expansions to derive the uniform little-o bound for the
aggregate tail and hence the finite convolution remainder. Independence is
not used in this probability partition; it is used in the separate convolution
recurrence.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Poisson

/-- The probability of exactly zero increments on `(t,t+ε]`. -/
def ppsIncrementZeroProbability
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (delta : ℝ → ℝ → Ω → ℕ) (t ε : ℝ) : ℝ :=
  ppsRealIncrementAtomProbability μ delta t ε 0

/-- The probability of exactly one increment on `(t,t+ε]`. -/
def ppsIncrementOneProbability
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (delta : ℝ → ℝ → Ω → ℕ) (t ε : ℝ) : ℝ :=
  ppsRealIncrementAtomProbability μ delta t ε 1

/-- The probability of at least two increments on `(t,t+ε]`. -/
def ppsIncrementMultiProbability
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (delta : ℝ → ℝ → Ω → ℕ) (t ε : ℝ) : ℝ :=
  (μ {ω | 2 ≤ delta t ε ω}).toReal

/-- The three event classes in the Bernoulli infinitesimal property form a
measurable disjoint partition, so their probabilities sum to one. -/
theorem pps_increment_zero_one_multi_probabilities_sum_one
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (delta : ℝ → ℝ → Ω → ℕ) (t ε : ℝ)
    (hDelta : Measurable (delta t ε)) :
    ppsIncrementZeroProbability μ delta t ε +
      ppsIncrementOneProbability μ delta t ε +
      ppsIncrementMultiProbability μ delta t ε = 1 := by
  classical
  let A₀ : Set Ω := {ω | delta t ε ω = 0}
  let A₁ : Set Ω := {ω | delta t ε ω = 1}
  let A₂ : Set Ω := {ω | 2 ≤ delta t ε ω}
  have hA₀ : MeasurableSet A₀ := by
    exact measurableSet_eq_fun hDelta measurable_const
  have hA₁ : MeasurableSet A₁ := by
    exact measurableSet_eq_fun hDelta measurable_const
  have hA₂ : MeasurableSet A₂ := by
    exact hDelta measurableSet_Ici
  have hDisj₀₁ : Disjoint A₀ A₁ := by
    apply Set.disjoint_left.mpr
    intro ω h₀ h₁
    norm_num [A₀, A₁] at h₀ h₁
    omega
  have hDisj₂ : Disjoint (A₀ ∪ A₁) A₂ := by
    apply Set.disjoint_left.mpr
    intro ω hLeft hRight
    rcases hLeft with h₀ | h₁
    · norm_num [A₀, A₂] at h₀ hRight
      omega
    · norm_num [A₁, A₂] at h₁ hRight
      omega
  have hPartition : (A₀ ∪ A₁) ∪ A₂ = Set.univ := by
    ext ω
    simp only [A₀, A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    omega
  have hFirst : μ (A₀ ∪ A₁) = μ A₀ + μ A₁ :=
    measure_union hDisj₀₁ hA₁
  have hTotal : μ A₀ + μ A₁ + μ A₂ = 1 := by
    have hUnion : μ ((A₀ ∪ A₁) ∪ A₂) = μ (A₀ ∪ A₁) + μ A₂ :=
      measure_union hDisj₂ hA₂
    rw [hPartition, measure_univ] at hUnion
    rw [hFirst] at hUnion
    simpa [add_assoc] using hUnion.symm
  have hA₀top : μ A₀ ≠ ∞ := measure_ne_top μ A₀
  have hA₁top : μ A₁ ≠ ∞ := measure_ne_top μ A₁
  have hA₂top : μ A₂ ≠ ∞ := measure_ne_top μ A₂
  have hSumTop : μ A₀ + μ A₁ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hA₀top, hA₁top⟩
  have hReal := congrArg ENNReal.toReal hTotal
  rw [ENNReal.toReal_add hSumTop hA₂top,
    ENNReal.toReal_add hA₀top hA₁top] at hReal
  simpa [ppsIncrementZeroProbability, ppsIncrementOneProbability,
    ppsIncrementMultiProbability, ppsRealIncrementAtomProbability,
    A₀, A₁, A₂] using hReal

/-- The source's uniform little-o expansions, stated directly for the real
probabilities of the increment events. This is the exact numerical content of
property (iv) for zero and one jumps; `t≥0` is retained. -/
def PpsIncrementFirstOrderBounds
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (delta : ℝ → ℝ → Ω → ℕ) (rate : ℝ) : Prop :=
  (∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
    ∀ t : ℝ, 0 ≤ t →
      |(ppsIncrementZeroProbability μ delta t ε - (1 - rate * ε)) / ε| < η) ∧
  (∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
    ∀ t : ℝ, 0 ≤ t →
      |(ppsIncrementOneProbability μ delta t ε - rate * ε) / ε| < η)

/-- Under the actual zero/one expansions in property (iv), the total
probability partition forces `P(ΔN≥2)=o(ε)` uniformly in the base time.
This avoids imposing time-independent remainder functions: uniformity is used
in precisely the quantifier order appearing in the source statement. -/
theorem pps_multi_jump_event_uniform_littleO_of_property_iv
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (delta : ℝ → ℝ → Ω → ℕ) (rate : ℝ)
    (hDelta : ∀ t ε, Measurable (delta t ε))
    (hIV : PpsIncrementFirstOrderBounds μ delta rate) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |ppsIncrementMultiProbability μ delta t ε / ε| < η := by
  rcases hIV with ⟨hZero, hOne⟩
  intro η hη
  have hHalf : 0 < η / 2 := by linarith
  filter_upwards [hZero (η / 2) hHalf, hOne (η / 2) hHalf,
    self_mem_nhdsWithin] with ε hZ hO hε
  have hεpos : 0 < ε := by simpa using hε
  intro t ht
  have hNorm := pps_increment_zero_one_multi_probabilities_sum_one μ delta t ε
    (hDelta t ε)
  have hTailEq : ppsIncrementMultiProbability μ delta t ε =
      -((ppsIncrementZeroProbability μ delta t ε - (1 - rate * ε)) +
        (ppsIncrementOneProbability μ delta t ε - rate * ε)) := by
    unfold ppsIncrementZeroProbability ppsIncrementOneProbability at hNorm ⊢
    dsimp [ppsIncrementMultiProbability] at hNorm ⊢
    linarith
  have hDivide : ppsIncrementMultiProbability μ delta t ε / ε =
      -((ppsIncrementZeroProbability μ delta t ε - (1 - rate * ε)) / ε +
        (ppsIncrementOneProbability μ delta t ε - rate * ε) / ε) := by
    rw [hTailEq]
    field_simp [ne_of_gt hεpos]
  rw [hDivide]
  calc
    abs (-((ppsIncrementZeroProbability μ delta t ε - (1 - rate * ε)) / ε +
        (ppsIncrementOneProbability μ delta t ε - rate * ε) / ε)) ≤
      |(ppsIncrementZeroProbability μ delta t ε - (1 - rate * ε)) / ε| +
        |(ppsIncrementOneProbability μ delta t ε - rate * ε) / ε| := by
          calc
            _ = abs ((ppsIncrementZeroProbability μ delta t ε - (1 - rate * ε)) / ε +
                (ppsIncrementOneProbability μ delta t ε - rate * ε) / ε) := abs_neg _
            _ ≤ _ := abs_add_le _ _
    _ < η := by linarith [hZ t ht, hO t ht]

/-- Apply the event-level property (iv) estimate to the actual finite
convolution remainder. The process/count convolution identity remains the
separate input from `PpsCharacterizationConvolutionGrouping`. -/
theorem pps_multi_jump_remainder_small_of_property_iv
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (rate : ℝ) (m : ℕ)
    (hDelta : ∀ t ε, Measurable (delta t ε))
    (hCountProbability : ∀ t : ℝ, 0 ≤ t → ∀ j,
      0 ≤ ppsRealCountAtomProbability μ N t j ∧
        ppsRealCountAtomProbability μ N t j ≤ 1)
    (hIV : PpsIncrementFirstOrderBounds μ delta rate) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
              ppsRealIncrementAtomProbability μ delta t ε k *
                ppsRealCountAtomProbability μ N t (m - k)) / ε| < η := by
  apply pps_grouped_residual_uniform_littleO_of_multi_jump_event
    μ N delta m hDelta hCountProbability
  intro η hη
  have hTail := pps_multi_jump_event_uniform_littleO_of_property_iv
    μ delta rate hDelta hIV η hη
  filter_upwards [hTail] with ε hε
  intro t ht
  exact hε t ht

/-- Specialize the event and remainder bridges to the increment actually
appearing in `pps-carac`, namely the natural-number difference
`N_(t+ε)-N_t`. This wrapper makes the identification of `delta` with the
process increment definitional instead of leaving it as an extra law. -/
theorem pps_process_multi_jump_remainder_small_of_property_iv
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (m : ℕ)
    (hIncrementMeasurable : ∀ t ε,
      Measurable (fun ω => N ω (t + ε) - N ω t))
    (hCountProbability : ∀ t : ℝ, 0 ≤ t → ∀ j,
      0 ≤ ppsRealCountAtomProbability μ N t j ∧
        ppsRealCountAtomProbability μ N t j ≤ 1)
    (hIV : PpsIncrementFirstOrderBounds μ
      (fun t ε ω => N ω (t + ε) - N ω t) rate) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
              ppsRealIncrementAtomProbability μ
                (fun t ε ω => N ω (t + ε) - N ω t) t ε k *
                ppsRealCountAtomProbability μ N t (m - k)) / ε| < η := by
  exact pps_multi_jump_remainder_small_of_property_iv
    μ N (fun t ε ω => N ω (t + ε) - N ω t) rate m hIncrementMeasurable
    hCountProbability hIV

end ProSto.Poisson
