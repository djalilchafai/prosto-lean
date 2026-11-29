import ProSto.Martingales.ConvexTransform

/-!
# Absolute values of martingales

Source: `ch-martingales.tex`, Lemma `marcvx`, corollary (a), lines 307–314.
The text says this follows from part (i). We instantiate the already-proved
convex-transform result with `φ x = |x|`; the norm on `ℝ` is convex, and the
integrability of each transformed coordinate is stated explicitly.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The absolute value of a real martingale is a submartingale, by applying
part (i) of `marcvx` to the convex function `x ↦ |x|`. -/
theorem abs_of_martingale_is_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ)
    (hX : Martingale X ℱ μ)
    (h_abs_integrable : ∀ n : ℕ, Integrable (fun ω => |X n ω|) μ) :
    Submartingale (fun n ω => |X n ω|) ℱ μ := by
  have h_abs_convex : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
  exact convex_transform_of_martingale μ ℱ X (fun x => |x|) hX
    h_abs_convex h_abs_integrable

end ProSto.Martingales
