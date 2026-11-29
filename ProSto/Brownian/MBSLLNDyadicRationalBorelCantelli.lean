import Mathlib.Probability.BrownianMotion.Basic
import ProSto.Brownian.MBSLLNDyadicRationalMarkovBound
import Mathlib.Probability.BorelCantelli

/-!
# Borel–Cantelli for the measurable rational Brownian block supremum

Source: `ch-brownien.tex:888–901`. This applies the source's summability and
first Borel–Cantelli steps directly to the measurable ENNReal representative
of the rational-time supremum of the squared ratio. It avoids an abstract
real-valued block variable; pathwise transfer to all times is handled by the
continuity and block-control lemmas in the preceding modules.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProSto.Brownian

theorem ae_eventually_dyadicRationalBlockSup_le_reciprocal_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (r : ℕ) :
    ∀ᵐ ω ∂P, ∃ N, ∀ n ≥ N,
      dyadicRationalBlockSupMeasurable hB n ω ≤
        ENNReal.ofReal ((1 / (r + 1 : ℝ)) ^ 2) := by
  let ε : ℝ := 1 / (r + 1 : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let bad : ℕ → Set Ω := fun n =>
    {ω | ENNReal.ofReal (ε ^ 2) < dyadicRationalBlockSupMeasurable hB n ω}
  have hbadBound (n : ℕ) : P (bad n) ≤
      ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    simpa [bad, ε] using dyadicRationalBlockSup_measure_lt_le hB n ε hε
  have hsumBound : ∑' n, P (bad n) ≤ ENNReal.ofReal (8 / ε ^ 2) * 2 := by
    calc
      ∑' n, P (bad n) ≤
          ∑' n, ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n :=
        ENNReal.tsum_le_tsum hbadBound
      _ = ENNReal.ofReal (8 / ε ^ 2) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  have hsumNeTop : ∑' n, P (bad n) ≠ ∞ := by
    apply ne_of_lt (lt_of_le_of_lt hsumBound ?_)
    finiteness
  have hfinite := MeasureTheory.ae_finite_setOfPred_mem hsumNeTop
  filter_upwards [hfinite] with ω hfinite
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hnot
  have hbad : ω ∈ bad n := by
    change ENNReal.ofReal (ε ^ 2) <
      dyadicRationalBlockSupMeasurable hB n ω
    exact lt_of_not_ge hnot
  have hle : n ≤ N := hN hbad
  omega

theorem ae_forall_eventually_dyadicRationalBlockSup_small
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ r : ℕ, ∃ N, ∀ n ≥ N,
      dyadicRationalBlockSupMeasurable hB n ω ≤
        ENNReal.ofReal ((1 / (r + 1 : ℝ)) ^ 2) := by
  rw [ae_all_iff]
  exact fun r => ae_eventually_dyadicRationalBlockSup_le_reciprocal_sq hB r

end ProSto.Brownian
