import ProSto.Brownian.PreBrownianNormalProduct
import ProSto.Brownian.PreBrownianUnitInterval
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Bases

/-! Constructive Hilbert ingredient for actual Brownian existence: a separable
Hilbert space embeds linearly isometrically into ℓ²(Nat). The countable Hilbert
basis is obtained from the generic Hilbert-basis theorem and disjoint balls;
no Nat basis or Brownian process is assumed. -/
open MeasureTheory ProbabilityTheory Set TopologicalSpace Function
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

theorem orthonormal_index_countable
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
    (v : ι → H) (hv : Orthonormal ℝ v) : Countable ι := by
  have hd : Pairwise (Disjoint on fun i => Metric.ball (v i) (1/2 : ℝ)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi : dist x (v i) < 1/2 := hxi
    have hj : dist x (v j) < 1/2 := hxj
    have htri := dist_triangle (v i) x (v j)
    rw [dist_comm (v i) x] at htri
    have hlt : dist (v i) (v j) < 1 := by linarith
    have hsq : dist (v i) (v j)^2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.inner_eq_zero hij]
      norm_num
    nlinarith [show 0 ≤ dist (v i) (v j) from dist_nonneg]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

theorem separableHilbert_exists_sequence_embedding
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] :
    Nonempty (H →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  have : Countable w := orthonormal_index_countable b b.orthonormal
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat w
  have hv := preBrownianSequenceBasis.orthonormal.comp i hi
  exact ⟨hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry⟩

/-- The actual interval Hilbert space has the required embedding; it is not a premise. -/
def sourcePreBrownianSequenceEmbedding : SourcePreBrownianHilbert →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  by
    letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    exact Classical.choice (separableHilbert_exists_sequence_embedding SourcePreBrownianHilbert)

end ProSto.Brownian
