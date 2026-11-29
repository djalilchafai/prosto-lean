import ProSto.Martingales.ConvexTransformSubmartingale

/-!
# Positive parts of submartingales

Source: `ch-martingales.tex`, Lemma `marcvx`, corollary (c), lines 312–314.
The source says this follows from part (ii). We instantiate that result with
`φ x = max x 0`, proving monotonicity and convexity explicitly. -/

open MeasureTheory

namespace ProSto.Martingales

/-- A submartingale remains a submartingale after taking positive parts, by
the increasing convex transformation corollary of `marcvx`. -/
theorem positivePart_of_submartingale_is_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (h_posPart_integrable : ∀ n : ℕ,
      Integrable (fun ω => max (X n ω) 0) μ) :
    Submartingale (fun n ω => max (X n ω) 0) ℱ μ := by
  have hφ_convex : ConvexOn ℝ Set.univ (fun x : ℝ => max x 0) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    apply max_le
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left y 0) hb)
    · exact add_nonneg
        (mul_nonneg ha (le_max_right x 0))
        (mul_nonneg hb (le_max_right y 0))
  have hφ_monotone : Monotone (fun x : ℝ => max x 0) := by
    intro x y hxy
    exact max_le (le_trans hxy (le_max_left y 0)) (le_max_right y 0)
  exact convex_increasing_transform_of_submartingale μ ℱ X
    (fun x => max x 0) hX hφ_convex hφ_monotone h_posPart_integrable

end ProSto.Martingales
