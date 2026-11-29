import ProSto.Poisson.PpsCharacterizationSourceRightQuotient
import ProSto.Poisson.PpsCharacterizationOdeFromQuotients

/-!
# Derive the Poisson marginals from the source process assumptions

Source: `ch-poisson.tex:827–850, 895–914`. This closes the process-facing
quotient-to-ODE link: property (iv) gives the zero-count quotient, the
previous source assembly gives every positive-count quotient, and the ODE
module derives continuity, differentiability, and then the marginal formula.
The process assumptions and the two-interval independent-increments contract
remain visible; this file does not assume any ODE or Poisson marginal formula.
-/

open MeasureTheory Filter
open ProbabilityTheory
open scoped ENNReal
open scoped Topology

namespace ProSto.Poisson

/-- The `m=0` edge of the finite convolution: a zero count at `t+ε` means
both a zero count at t and a zero increment. This case is kept separate
because the grouped `k=0,1,≥2` theorem is stated for positive m. -/
theorem pps_process_zero_count_convolution
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ)
    (hNzero : ∀ᵐ ω ∂μ, N ω 0 = 0)
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ s u : ℝ, 0 ≤ s → s ≤ u → N ω s ≤ N ω u)
    (hIndependentAdjacent : PpsIndependentAdjacentIncrements μ N)
    (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ppsRealCountAtomProbability μ N (t + ε) 0 =
      ppsRealIncrementAtomProbability μ
        (fun s r ω => N ω (s + r) - N ω s) t ε 0 *
      ppsRealCountAtomProbability μ N t 0 := by
  let Δ : Ω → ℕ := fun ω => N ω (t + ε) - N ω t
  have hAdd : ∀ᵐ ω ∂μ, N ω (t + ε) = N ω t + Δ ω := by
    filter_upwards [hMonotone] with ω hω
    dsimp [Δ]
    calc
      N ω (t + ε) = (N ω (t + ε) - N ω t) + N ω t :=
        (Nat.sub_add_cancel
          (hω t (t + ε) ht (by linarith : t ≤ t + ε))).symm
      _ = N ω t + (N ω (t + ε) - N ω t) := Nat.add_comm _ _
  have hEvent : {ω | N ω (t + ε) = 0} =ᵐ[μ]
      ({ω | Δ ω = 0} ∩ {ω | N ω t = 0}) := by
    filter_upwards [hAdd] with ω hω
    rw [hω]
    apply propext
    simp [Set.mem_inter_iff, Δ, Nat.add_eq_zero_iff, and_comm]
  have hAdjacent := hIndependentAdjacent 0 t (t + ε)
    (by norm_num) ht (by linarith)
  have hInitialIncrement_eq_count :
      (fun ω => N ω t - N ω 0) =ᵐ[μ] fun ω => N ω t := by
    filter_upwards [hNzero] with ω hω
    simp [hω]
  have hIndep : IndepFun Δ (fun ω => N ω t) μ := by
    have hFutureIndependentInitialIncrement :
        IndepFun Δ (fun ω => N ω t - N ω 0) μ := by
      simpa [Δ] using hAdjacent.symm
    exact hFutureIndependentInitialIncrement.congr
      (Filter.Eventually.of_forall fun _ => rfl) hInitialIncrement_eq_count
  have hFactor : μ {ω | N ω (t + ε) = 0} =
      μ {ω | Δ ω = 0} * μ {ω | N ω t = 0} := by
    calc
      μ {ω | N ω (t + ε) = 0} = μ ({ω | Δ ω = 0} ∩ {ω | N ω t = 0}) :=
        measure_congr hEvent
      _ = μ {ω | Δ ω = 0} * μ {ω | N ω t = 0} := by
        have h := hIndep.measure_inter_preimage_eq_mul
          ({0} : Set ℕ) ({0} : Set ℕ) (measurableSet_singleton 0)
          (measurableSet_singleton 0)
        change μ ((fun ω => Δ ω) ⁻¹' ({0} : Set ℕ) ∩
          (fun ω => N ω t) ⁻¹' ({0} : Set ℕ)) = _
        exact h
  have hTop₁ : μ {ω | Δ ω = 0} ≠ ∞ := ne_of_lt (measure_lt_top μ _)
  have hTop₂ : μ {ω | N ω t = 0} ≠ ∞ := ne_of_lt (measure_lt_top μ _)
  change (μ {ω | N ω (t + ε) = 0}).toReal = _
  rw [hFactor, ENNReal.toReal_mul]
  · rfl

/-- Under the source assumptions for implication (iv)⇒(iii), the count at each
time has the Poisson distribution. The theorem first derives the actual
right-quotient hypotheses from property (iv) and the process convolution,
then invokes the source integrating-factor argument. -/
theorem pps_process_has_poisson_marginals
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (rate : ℝ)
    (hNmeas : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hNzero : ∀ᵐ ω ∂μ, N ω 0 = 0)
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ s u : ℝ, 0 ≤ s → s ≤ u → N ω s ≤ N ω u)
    (hIndependentAdjacent : PpsIndependentAdjacentIncrements μ N)
    (hIV : PpsIncrementFirstOrderBounds μ
      (fun t ε ω => N ω (t + ε) - N ω t) rate) :
    ∀ t : ℝ, 0 ≤ t → ∀ m : ℕ,
      (μ {ω | N ω t = m}).toReal =
        Real.exp (-rate * t) * (rate * t) ^ m / (m.factorial : ℝ) := by
  let X : ℝ → Ω → ℕ := fun t ω => N ω t
  let p : ℝ → ℕ → ℝ := fun t m =>
    ppsRealCountAtomProbability μ N t m
  have hStart : X 0 =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hNzero] with ω hω
    simp [X, hω]
  have hMarginal : ∀ t m,
      p t m = (μ {ω | X t ω = m}).toReal := by
    intro t m
    rfl
  have hRightZero : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) 0 - p s 0) / ε - (-rate * p s 0)| < η := by
    intro η hη
    rcases hIV with ⟨hZero, _⟩
    filter_upwards [hZero η hη, self_mem_nhdsWithin] with ε hε hεmem
    have hεpos : 0 < ε := by simpa using hεmem
    intro s hs
    have hConv := pps_process_zero_count_convolution μ N hNzero hMonotone
      hIndependentAdjacent s ε hs hεpos
    have hSmall := hε s hs
    have hq : ppsRealIncrementAtomProbability μ
        (fun t ε ω => N ω (t + ε) - N ω t) s ε 0 =
        1 - rate * ε +
          (ppsRealIncrementAtomProbability μ
            (fun t ε ω => N ω (t + ε) - N ω t) s ε 0 - (1 - rate * ε)) := by ring
    have hSmall' : |(ppsRealIncrementAtomProbability μ
        (fun t ε ω => N ω (t + ε) - N ω t) s ε 0 - (1 - rate * ε)) / ε| < η := by
      simpa [ppsIncrementZeroProbability, ppsRealIncrementAtomProbability] using hSmall
    have hBound : ∀ j, 0 ≤ p s j ∧ p s j ≤ 1 := by
      intro j
      dsimp [p, ppsRealCountAtomProbability]
      constructor
      · exact ENNReal.toReal_nonneg
      · have hle : μ {ω | N ω s = j} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        have hr := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hle
        simpa [measure_univ] using hr
    have hp : p s 0 ≤ 1 := (hBound 0).2
    have hIdentity :
        ((p (s + ε) 0 - p s 0) / ε) - (-rate * p s 0) =
          p s 0 * ((ppsRealIncrementAtomProbability μ
            (fun t ε ω => N ω (t + ε) - N ω t) s ε 0 - (1 - rate * ε)) / ε) := by
      have hConv' : p (s + ε) 0 =
          ppsRealIncrementAtomProbability μ
            (fun t r ω => N ω (t + r) - N ω t) s ε 0 * p s 0 := by
        simpa [p, ppsRealCountAtomProbability] using hConv
      rw [hConv', hq]
      field_simp [ne_of_gt hεpos]
      ring
    rw [hIdentity]
    have hpabs : |p s 0| ≤ 1 := by
      simpa [abs_of_nonneg (hBound 0).1] using hp
    calc
      |p s 0 * ((ppsRealIncrementAtomProbability μ
          (fun t ε ω => N ω (t + ε) - N ω t) s ε 0 - (1 - rate * ε)) / ε)|
          = |p s 0| * |(ppsRealIncrementAtomProbability μ
              (fun t ε ω => N ω (t + ε) - N ω t) s ε 0 - (1 - rate * ε)) / ε| := by rw [abs_mul]
      _ ≤ 1 * |(ppsRealIncrementAtomProbability μ
          (fun t ε ω => N ω (t + ε) - N ω t) s ε 0 - (1 - rate * ε)) / ε| :=
        mul_le_mul_of_nonneg_right hpabs (abs_nonneg _)
      _ < η := by simpa using hSmall'
  have hRightPositive : ∀ m : ℕ, 0 < m → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) m - p s m) / ε -
            (-rate * p s m + rate * p s (m - 1))| < η := by
    intro m hm η hη
    have h := pps_process_positive_count_right_quotient
      μ N rate m hm hNmeas hNzero hMonotone hIndependentAdjacent hIV η hη
    filter_upwards [h] with ε hε
    intro s hs
    simpa [p, ppsRealCountAtomProbability] using hε s hs
  have hFormula := pps_marginals_formula_of_uniform_right_quotients
    μ X p rate hStart hMarginal hRightZero hRightPositive
  intro t ht m
  have h := hFormula m t ht
  simpa [X, p, ppsRealCountAtomProbability] using h

end ProSto.Poisson
