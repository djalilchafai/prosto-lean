import Mathlib.Probability.Independence.Integration

/-!
# Factorization of the cross moments in quadratic variation

Source: `ch-brownien.tex`, proof of `bmvar`, item (i), lines 531–533. The
course factors the expectation of the product of two squared increments by
independence. We state finite integrability of each square explicitly; this
also makes the cross product integrable by independence. The disjoint-increment
wrapper records the interval geometry, while the independent-increments
property itself remains an explicit input.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Brownian

/-- Independent real random variables with integrable squared magnitudes have
an integrable product of squares, and its expectation factors. This is the
cross-moment step used in the `bmvar` calculation. -/
theorem independent_square_cross_expectation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (hXY : X ⟂ᵢ[μ] Y)
    (hX : Integrable (fun ω => |X ω| ^ 2) μ)
    (hY : Integrable (fun ω => |Y ω| ^ 2) μ) :
    Integrable (fun ω => |X ω| ^ 2 * |Y ω| ^ 2) μ ∧
      (∫ ω, |X ω| ^ 2 * |Y ω| ^ 2 ∂μ) =
        (∫ ω, |X ω| ^ 2 ∂μ) * (∫ ω, |Y ω| ^ 2 ∂μ) := by
  let squareX : Ω → ℝ := fun ω => |X ω| ^ 2
  let squareY : Ω → ℝ := fun ω => |Y ω| ^ 2
  have hSquares : squareX ⟂ᵢ[μ] squareY :=
    hXY.comp (φ := fun x : ℝ => |x| ^ 2) (ψ := fun y : ℝ => |y| ^ 2)
      (by fun_prop) (by fun_prop)
  have hSquareX : Integrable squareX μ := hX
  have hSquareY : Integrable squareY μ := hY
  constructor
  · change Integrable (squareX * squareY) μ
    exact hSquares.integrable_mul hSquareX hSquareY
  · simpa [squareX, squareY] using
      hSquares.integral_mul_eq_mul_integral
        hSquareX.aestronglyMeasurable hSquareY.aestronglyMeasurable

/-- Specialization to two disjoint time intervals. The ordering assumptions
match successive partition intervals; `hIndependent` is the Brownian
independent-increments property for these intervals. -/
theorem disjoint_increment_square_cross_expectation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ → Ω → ℝ) (s t u v : ℝ)
    (_hst : s ≤ t) (_htu : t ≤ u) (_huv : u ≤ v)
    (hIndependent : (fun ω => B t ω - B s ω) ⟂ᵢ[μ]
      (fun ω => B v ω - B u ω))
    (hFirstSquare : Integrable
      (fun ω => |B t ω - B s ω| ^ 2) μ)
    (hSecondSquare : Integrable
      (fun ω => |B v ω - B u ω| ^ 2) μ) :
    Integrable (fun ω => |B t ω - B s ω| ^ 2 *
      |B v ω - B u ω| ^ 2) μ ∧
      (∫ ω, |B t ω - B s ω| ^ 2 * |B v ω - B u ω| ^ 2 ∂μ) =
        (∫ ω, |B t ω - B s ω| ^ 2 ∂μ) *
          (∫ ω, |B v ω - B u ω| ^ 2 ∂μ) := by
  exact independent_square_cross_expectation μ
    (fun ω => B t ω - B s ω) (fun ω => B v ω - B u ω)
    hIndependent hFirstSquare hSecondSquare

end ProSto.Brownian
