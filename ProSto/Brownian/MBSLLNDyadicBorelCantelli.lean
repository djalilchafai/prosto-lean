import ProSto.Brownian.MBSLLNDyadicMarkovBound

/-!
# The dyadic Borel–Cantelli assembly in the Brownian strong law

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 888–901. For each rational
threshold `1/(r+1)`, summability of the dyadic bad-event probabilities gives an
a.e. eventual block bound. Countably intersecting these full-measure events
is the source's final `ε=1/r` step. The block supremum `S n` and its moment
bound are explicit inputs: constructing the measurable continuous supremum and
deriving its bound from continuous Doob are separate open steps.
-/

open MeasureTheory
open Filter
open scoped ENNReal Topology

namespace ProSto.Brownian

/-- For a fixed rational threshold, the source's dyadic bad events occur only
finitely often, by the first Borel–Cantelli lemma. -/
theorem ae_eventually_dyadicBlockSup_le_reciprocal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : ℕ → Ω → ℝ) (r : ℕ)
    (hS_meas : ∀ n, Measurable (S n))
    (hS_nonneg : ∀ n ω, 0 ≤ S n ω)
    (hMoment : ∀ n, ∫⁻ ω, ENNReal.ofReal ((S n ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n)) :
    ∀ᵐ ω ∂μ, ∃ N, ∀ n ≥ N, S n ω ≤ 1 / (r + 1 : ℝ) := by
  let ε : ℝ := 1 / (r + 1 : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let bad : ℕ → Set Ω := fun n => {ω | ε < S n ω}
  have hbadBound (n : ℕ) : μ (bad n) ≤
      ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    simpa [bad, ε] using
      dyadicBlockSup_measure_lt_le_of_secondMoment S n ε hε (hS_meas n)
        (hS_nonneg n) (hMoment n)
  have hsumBound : ∑' n, μ (bad n) ≤ ENNReal.ofReal (8 / ε ^ 2) * 2 := by
    calc
      ∑' n, μ (bad n) ≤ ∑' n, ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n :=
        ENNReal.tsum_le_tsum hbadBound
      _ = ENNReal.ofReal (8 / ε ^ 2) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  have hsumNeTop : ∑' n, μ (bad n) ≠ ∞ := by
    apply ne_of_lt (lt_of_le_of_lt hsumBound ?_)
    finiteness
  have hfinite := MeasureTheory.ae_finite_setOfPred_mem hsumNeTop
  filter_upwards [hfinite] with ω hfinite
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hnot
  have hbad : ω ∈ bad n := by
    change ε < S n ω
    exact lt_of_not_ge hnot
  have hle : n ≤ N := hN hbad
  omega

/-- Countable intersection of the source's full-measure events for thresholds
`1/(r+1)`. This is the dyadic Borel–Cantelli part of the almost-sure argument;
identifying `S n` with the continuous-time block supremum is left to its caller. -/
theorem ae_forall_eventually_dyadicBlockSup_small
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : ℕ → Ω → ℝ)
    (hS_meas : ∀ n, Measurable (S n))
    (hS_nonneg : ∀ n ω, 0 ≤ S n ω)
    (hMoment : ∀ n, ∫⁻ ω, ENNReal.ofReal ((S n ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n)) :
    ∀ᵐ ω ∂μ, ∀ r : ℕ, ∃ N, ∀ n ≥ N, S n ω ≤ 1 / (r + 1 : ℝ) := by
  rw [ae_all_iff]
  exact fun r => ae_eventually_dyadicBlockSup_le_reciprocal
    S r hS_meas hS_nonneg hMoment

end ProSto.Brownian
