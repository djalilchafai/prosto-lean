import ProSto.Martingales.ConvexTransform

/-!
# Squares of square-integrable martingales

Source: `ch-martingales.tex`, Lemma `marcvx`, corollary (b), lines 309–312.
The course obtains the result from part (i) with `φ(x) = x²`. We use the
general convex-transform result, prove the square function convex on `ℝ`, and
derive integrability of each square from the stated `L²` assumption.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The squares of a square-integrable martingale form a submartingale, by
applying part (i) of `marcvx` to `x ↦ x²`. -/
theorem square_of_martingale_is_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ)
    (hX : Martingale X ℱ μ)
    (hX_square_integrable : ∀ n : ℕ, MemLp (X n) 2 μ) :
    Submartingale (fun n ω => (X n ω) ^ 2) ℱ μ := by
  have h_square_convex : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
    simpa only [pow_two] using
      (even_two.convexOn_pow : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2))
  have h_square_integrable :
      ∀ n : ℕ, Integrable (fun ω => (X n ω) ^ 2) μ := by
    intro n
    exact (hX_square_integrable n).integrable_sq
  exact convex_transform_of_martingale μ ℱ X (fun x => x ^ 2) hX
    h_square_convex h_square_integrable

end ProSto.Martingales
