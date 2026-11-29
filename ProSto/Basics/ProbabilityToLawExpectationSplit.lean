import Mathlib

/-!
# Test-function expectation split for convergence in probability

Source: `ch-rappels.tex`, proof that convergence in probability implies
convergence in law, lines 328–341. For a bounded uniformly continuous test
function, this module formalizes the displayed split over
`{|Xₙ-X|<δ}` and `{|Xₙ-X|≥δ}` and proves the estimate
`|E f(Xₙ)-E f(X)| ≤ η + 2‖f‖∞ P(|Xₙ-X|≥δ)`.
It is the expectation estimate for a fixed `n`; the full convergence-in-law
conclusion and the choice of successive tolerances are not asserted here.
-/

open MeasureTheory

namespace ProSto.Basics

/-- The exact near-event/far-event estimate used in `ch-rappels.tex:333–339`.
The near-event bound comes from uniform continuity; the far-event bound uses
`|f|≤B`. The event is exactly `{δ ≤ |Xₙ-X|}`, complementary to the strict
near event. -/
theorem probability_test_function_expectation_split
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn X : Ω → ℝ) (hXn : Measurable Xn) (hX : Measurable X)
    (f : ℝ → ℝ) (hf : Continuous f)
    (B η δ : ℝ) (_hB : 0 ≤ B) (hη : 0 ≤ η) (_hδ : 0 < δ)
    (hBound : ∀ x, |f x| ≤ B)
    (hUniform : ∀ x y, |x - y| ≤ δ → |f x - f y| ≤ η) :
    |(∫ ω, f (Xn ω) ∂μ) - ∫ ω, f (X ω) ∂μ| ≤
      η + 2 * B * μ.real {ω | δ ≤ |Xn ω - X ω|} := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hBound 0)
  let A : Set Ω := {ω | δ ≤ |Xn ω - X ω|}
  have hA : MeasurableSet A := by
    change MeasurableSet ((fun ω => |Xn ω - X ω|) ⁻¹' Set.Ici δ)
    exact MeasurableSet.preimage measurableSet_Ici (measurable_abs.comp (hXn.sub hX))
  have hfXn : Integrable (fun ω => f (Xn ω)) μ :=
    Integrable.of_bound ((hf.measurable.comp hXn).aestronglyMeasurable) B
      (Filter.Eventually.of_forall fun ω => by simpa using hBound (Xn ω))
  have hfX : Integrable (fun ω => f (X ω)) μ :=
    Integrable.of_bound ((hf.measurable.comp hX).aestronglyMeasurable) B
      (Filter.Eventually.of_forall fun ω => by simpa using hBound (X ω))
  have hdiff : Integrable (fun ω => f (Xn ω) - f (X ω)) μ := hfXn.sub hfX
  have hsplit : ∀ ω, |f (Xn ω) - f (X ω)| ≤
      η + (2 * B) • A.indicator (fun _ : Ω => (1 : ℝ)) ω := by
    intro ω
    by_cases hnear : |Xn ω - X ω| < δ
    · have hclose : |Xn ω - X ω| ≤ δ := le_of_lt hnear
      have hval := hUniform (Xn ω) (X ω) hclose
      have hnot : ω ∉ A := by simpa [A] using hnear
      simpa [hnot, A, Set.indicator_apply] using hval
    · have hbad : ω ∈ A := by
        simp only [A, Set.mem_ofPred_eq]
        exact le_of_not_gt hnear
      have hval : |f (Xn ω) - f (X ω)| ≤ 2 * B := by
        calc
          |f (Xn ω) - f (X ω)| ≤ |f (Xn ω)| + |f (X ω)| := abs_sub _ _
          _ ≤ B + B := add_le_add (hBound _) (hBound _)
          _ = 2 * B := by ring
      calc
        |f (Xn ω) - f (X ω)| ≤ 2 * B := hval
        _ ≤ η + (2 * B) • A.indicator (fun _ : Ω => (1 : ℝ)) ω := by
          simp [hbad]
          nlinarith [hη, hB0]
  have hg : Integrable
      (fun ω => η + (2 * B) • A.indicator (fun _ : Ω => (1 : ℝ)) ω) μ := by
    exact (integrable_const η).add
      (((integrable_const (1 : ℝ)).indicator hA).smul (2 * B))
  have hmono : (fun ω => |f (Xn ω) - f (X ω)|) ≤ᵐ[μ]
      (fun ω => η + (2 * B) • A.indicator (fun _ : Ω => (1 : ℝ)) ω) := by
    filter_upwards with ω
    exact hsplit ω
  have hsplitInt : (∫ ω, |f (Xn ω) - f (X ω)| ∂μ) ≤
      η + 2 * B * μ.real A := by
    calc
      (∫ ω, |f (Xn ω) - f (X ω)| ∂μ) ≤
          ∫ ω, (η + (2 * B) • A.indicator (fun _ : Ω => (1 : ℝ)) ω) ∂μ :=
        integral_mono_ae hdiff.abs hg hmono
      _ = (∫ ω, (fun _ : Ω => η) ω ∂μ) +
          (∫ ω, (2 * B) • A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂μ) := by
        exact
          (integral_add (integrable_const η)
            (((integrable_const (1 : ℝ)).indicator hA).smul (2 * B)))
      _ = η + 2 * B * μ.real A := by
        rw [integral_const, integral_smul, integral_indicator_const (1 : ℝ) hA]
        simp [IsProbabilityMeasure.measure_univ, Measure.real_def]
  rw [← integral_sub hfXn hfX]
  calc
    |∫ ω, (f (Xn ω) - f (X ω)) ∂μ| ≤
        ∫ ω, |f (Xn ω) - f (X ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ η + 2 * B * μ.real A := hsplitInt
    _ = η + 2 * B * μ.real {ω | δ ≤ |Xn ω - X ω|} := by rfl

end ProSto.Basics
