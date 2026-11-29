import ProSto.Brownian.QuadraticVariationSquareExpansion

/-!
# Integrating the finite square expansion for Brownian quadratic variation

Source: `ch-brownien.tex`, proof of `bmvar`, item (i), lines 530–532. Starting
from the pointwise finite expansion, this module moves the integral through
the finite sums of fourth-power and cross terms. Integrability of each such
term is an explicit hypothesis. The Brownian fourth-moment and independent-
increment identities are not proved here; they are the next probabilistic
substitution in the source calculation.
-/

open MeasureTheory

namespace ProSto.Brownian

/-- The integral of the square of a finite sum of squared increments is
the sum of the fourth moments plus twice the sum of cross moments. The inner
index `i ∈ range j` encodes the source's `i < j`. -/
theorem integral_quadratic_variation_sum_square
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (increment : ℕ → Ω → ℝ) (n : ℕ)
    (hFourth : ∀ i ∈ Finset.range n,
      Integrable (fun ω => |increment i ω| ^ 4) μ)
    (hCross : ∀ j ∈ Finset.range n, ∀ i ∈ Finset.range j,
      Integrable (fun ω => |increment i ω| ^ 2 * |increment j ω| ^ 2) μ) :
    (∫ ω, (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 ∂μ) =
      (∑ i ∈ Finset.range n,
        ∫ ω, |increment i ω| ^ 4 ∂μ) +
        2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
          ∫ ω, |increment i ω| ^ 2 * |increment j ω| ^ 2 ∂μ := by
  let fourth (i : ℕ) : Ω → ℝ := fun ω => |increment i ω| ^ 4
  let cross (j i : ℕ) : Ω → ℝ :=
    fun ω => |increment i ω| ^ 2 * |increment j ω| ^ 2
  let fourthSum : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, fourth i ω
  let crossSum : Ω → ℝ := fun ω =>
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, cross j i ω
  have hFourthSum : Integrable fourthSum μ := by
    exact integrable_finsetSum (Finset.range n) (fun i hi => hFourth i hi)
  have hCrossInner (j : ℕ) (hj : j ∈ Finset.range n) :
      Integrable (fun ω => ∑ i ∈ Finset.range j, cross j i ω) μ := by
    apply integrable_finsetSum (Finset.range j)
    intro i hi
    exact hCross j hj i hi
  have hCrossSum : Integrable crossSum μ := by
    apply integrable_finsetSum (Finset.range n)
    intro j hj
    exact hCrossInner j hj
  have hExpanded : Integrable (fun ω => fourthSum ω + 2 * crossSum ω) μ :=
    hFourthSum.add (hCrossSum.const_mul 2)
  have hPointwise (ω : Ω) :
      (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 =
        fourthSum ω + 2 * crossSum ω := by
    simpa [fourthSum, crossSum, fourth, cross] using
      quadratic_variation_sum_square_expansion increment n ω
  have hExpandedAE :
      (fun ω => (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2) =ᵐ[μ]
        (fun ω => fourthSum ω + 2 * crossSum ω) :=
    Filter.Eventually.of_forall hPointwise
  have hFourthIntegral :
      (∫ ω, fourthSum ω ∂μ) =
        ∑ i ∈ Finset.range n, ∫ ω, fourth i ω ∂μ := by
    change (∫ ω, ∑ i ∈ Finset.range n, fourth i ω ∂μ) = _
    exact integral_finsetSum (Finset.range n) (fun i hi => hFourth i hi)
  have hCrossIntegral :
      (∫ ω, crossSum ω ∂μ) =
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
          ∫ ω, cross j i ω ∂μ := by
    change (∫ ω, ∑ j ∈ Finset.range n,
        ∑ i ∈ Finset.range j, cross j i ω ∂μ) = _
    rw [integral_finsetSum (Finset.range n) (fun j hj => hCrossInner j hj)]
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_finsetSum (Finset.range j) (fun i hi => hCross j hj i hi)
  calc
    (∫ ω, (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 ∂μ) =
        ∫ ω, fourthSum ω + 2 * crossSum ω ∂μ := integral_congr_ae hExpandedAE
    _ = (∫ ω, fourthSum ω ∂μ) + ∫ ω, 2 * crossSum ω ∂μ :=
      integral_add hFourthSum (hCrossSum.const_mul 2)
    _ = (∑ i ∈ Finset.range n, ∫ ω, fourth i ω ∂μ) +
          2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
            ∫ ω, cross j i ω ∂μ := by
      rw [hFourthIntegral, integral_const_mul, hCrossIntegral]

end ProSto.Brownian
