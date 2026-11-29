import ProSto.Markov.AbsorptionSourceFirstHit

/-!
# Both source absorption systems and closed-target generator identities

Source: `ch-markov.tex:abs`. All quantities below are actual probabilities
or extended expectations of the least entrance time under the constructed
homogeneous Markov path law. Finite substitutions, first-step disintegration
and monotone convergence are supplied by the preceding absorption modules.
-/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

def sourceFirstHitProbability (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) (x : E) : ℝ≥0∞ :=
  homogeneousMarkovPathMeasure K hrow x {ω | sourcePathFirstHit F ω < ⊤}

def sourceFirstHitMean (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) (x : E) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit F ω)
    ∂homogeneousMarkovPathMeasure K hrow x

theorem sourceFirstHitProbability_eq_eventual (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) (x : E) :
    sourceFirstHitProbability K hrow F x = eventualHittingProbability K hrow F x := by
  rw [sourceFirstHitProbability, ← everHitSet_eq_firstHit_finite]
  rfl

theorem sourceFirstHitMean_eq_pathMean (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) (x : E) :
    sourceFirstHitMean K hrow F x =
      ∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow x := by
  simp only [sourceFirstHitMean, pathHittingTime_eq_sourcePathFirstHit]

/-- The two minimal nonnegative systems in the source, retaining infinity
in the expected entrance time and in competing nonnegative solutions. -/
theorem sourceAbsorption_minimal_systems (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) :
    (∀ x ∈ F, sourceFirstHitProbability K hrow F x = 1) ∧
    (∀ x ∉ F, sourceFirstHitProbability K hrow F x =
      ∑' y, K x y * sourceFirstHitProbability K hrow F y) ∧
    (∀ a : E → ℝ≥0∞, (∀ x ∈ F, a x = 1) →
      (∀ x ∉ F, a x = ∑' y, K x y * a y) →
      ∀ x, sourceFirstHitProbability K hrow F x ≤ a x) ∧
    (∀ x ∈ F, sourceFirstHitMean K hrow F x = 0) ∧
    (∀ x ∉ F, sourceFirstHitMean K hrow F x =
      1 + ∑' y, K x y * sourceFirstHitMean K hrow F y) ∧
    (∀ m : E → ℝ≥0∞, (∀ x ∈ F, m x = 0) →
      (∀ x ∉ F, m x = 1 + ∑' y, K x y * m y) →
      ∀ x, sourceFirstHitMean K hrow F x ≤ m x) := by
  have hF : MeasurableSet F := Set.to_countable F |>.measurableSet
  obtain ⟨haF, haS, haM⟩ := eventualHittingProbability_minimal_solution K hrow F hF
  obtain ⟨hmF, hmS, hmM⟩ := pathMeanHittingTime_minimalSolution K hrow F hF
  simp only [sourceFirstHitProbability_eq_eventual, sourceFirstHitMean_eq_pathMean]
  exact ⟨haF, haS, haM, hmF, hmS, hmM⟩

/-- Closed-target harmonicity and the extended Poisson equation. Closedness
is exactly absence of transitions from the target to its complement. -/
theorem sourceAbsorption_closed_systems (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E)
    (hclosed : ∀ x ∈ F, ∀ y ∉ F, K x y = 0) :
    (∀ x, (∑' y, K x y * sourceFirstHitProbability K hrow F y) =
      sourceFirstHitProbability K hrow F x) ∧
    (∀ x, (if x ∈ F then 0 else 1) +
      (∑' y, K x y * sourceFirstHitMean K hrow F y) =
        sourceFirstHitMean K hrow F x) := by
  obtain ⟨haF, haS, _, hmF, hmS, _⟩ := sourceAbsorption_minimal_systems K hrow F
  constructor
  · intro x
    by_cases hx : x ∈ F
    · rw [haF x hx]
      calc
        (∑' y, K x y * sourceFirstHitProbability K hrow F y) = ∑' y, K x y := by
          apply tsum_congr
          intro y
          by_cases hy : y ∈ F
          · rw [haF y hy, mul_one]
          · rw [hclosed x hx y hy, zero_mul]
        _ = 1 := hrow x
    · exact (haS x hx).symm
  · intro x
    by_cases hx : x ∈ F
    · simp only [hx, ite_true, zero_add, hmF x hx]
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      by_cases hy : y ∈ F
      · rw [hmF y hy, mul_zero]
      · rw [hclosed x hx y hy, zero_mul]
    · simpa only [hx, ite_false] using (hmS x hx).symm

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- A finite extended row sum converts to the literal real matrix action.
Finiteness of each product is derived, so unreachable states with infinite
mean cause no additional integrability premise. -/
theorem sourceAbsorption_real_row (K : E → E → ℝ≥0∞) (m : E → ℝ≥0∞) (x : E)
    (hs : (∑' y, K x y * m y) ≠ ⊤) :
    (∑' y, K x y * m y).toReal = ∑' y, (K x y).toReal * (m y).toReal := by
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hs)]
  simp only [ENNReal.toReal_mul]

/-- Literal real generator equations wherever the corresponding extended
mean is finite; infinity is never silently replaced by zero in the premise. -/
theorem sourceAbsorption_closed_generators (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E)
    (hclosed : ∀ x ∈ F, ∀ y ∉ F, K x y = 0) :
    (∀ x, (∑' y, (K x y).toReal *
        (sourceFirstHitProbability K hrow F y).toReal) -
      (sourceFirstHitProbability K hrow F x).toReal = 0) ∧
    (∀ x, sourceFirstHitMean K hrow F x ≠ ⊤ →
      (∑' y, (K x y).toReal * (sourceFirstHitMean K hrow F y).toReal) -
        (sourceFirstHitMean K hrow F x).toReal = -(if x ∈ F then 0 else 1 : ℝ)) := by
  obtain ⟨ha, hm⟩ := sourceAbsorption_closed_systems K hrow F hclosed
  have hafin (x : E) : sourceFirstHitProbability K hrow F x ≠ ⊤ := by
    exact measure_ne_top _ _
  constructor
  · intro x
    have hsum : (∑' y, K x y * sourceFirstHitProbability K hrow F y) ≠ ⊤ := by
      rw [ha x]
      exact hafin x
    have he := congrArg ENNReal.toReal (ha x)
    rw [sourceAbsorption_real_row K _ x hsum] at he
    exact sub_eq_zero.mpr he
  · intro x hx
    have hs : (∑' y, K x y * sourceFirstHitMean K hrow F y) ≠ ⊤ := by
      apply ne_top_of_le_ne_top hx
      rw [← hm x]
      exact le_add_left le_rfl
    have he := congrArg ENNReal.toReal (hm x)
    rw [ENNReal.toReal_add (by split_ifs <;> simp) hs,
      sourceAbsorption_real_row K _ x hs] at he
    by_cases hxf : x ∈ F <;> simp only [hxf, ite_true, ite_false,
      ENNReal.toReal_zero, ENNReal.toReal_one] at he ⊢ <;> linarith

end ProSto.Markov
