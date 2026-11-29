import ProSto.Brownian.MBSLLNDyadicRationalPathwiseLimit
import ProSto.Brownian.MBSLLNAllPositiveMomentsLp

/-! Full active `MBSLLN`, ch-brownien.tex:836–901. The Gaussian moment
calculation and finite-grid Doob / continuity / Borel–Cantelli proof are
assembled with no block-bound or modification contract left as an input. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

theorem MBSLLN_full_source_theorem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / (t : ℝ)) atTop (𝓝 0)) ∧
    (∀ p : ℝ, 1 ≤ p →
      (∀ t : ℝ≥0, t ≠ 0 → MemLp (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P) ∧
      Tendsto (fun t : ℝ≥0 => lpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P)
        atTop (𝓝 0)) ∧
    TendstoInMeasure P (fun t : ℝ≥0 => fun ω => B t ω / (t : ℝ)) atTop (fun _ => 0) := by
  refine ⟨ae_brownian_ratio_tendsto_zero_of_rational_block_bounds hB, ?_, ?_⟩
  · intro p hp
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    exact ⟨fun t ht => brownian_ratio_memLp hB t ht p hp0,
      brownian_ratio_lpNorm_tendsto_zero hB p hp0⟩
  · exact brownian_ratio_tendstoInMeasure hB 2 (by norm_num)

end ProSto.Brownian
