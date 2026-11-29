import ProSto.Brownian.MBSLLNDyadicBorelCantelli

/-!
# Convergence of the dyadic block suprema

Source: the last countable-threshold step in the proof of `MBSLLN`,
`ch-brownien.tex:899–901`. This turns the all-threshold eventual bounds supplied
by dyadic Borel–Cantelli into almost-sure convergence of the block sequence
`S n` to zero. The separate pathwise argument transferring block bounds to
arbitrary continuous times is not included.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Brownian

/-- The all-threshold dyadic Borel–Cantelli conclusion implies that the block
supremum sequence tends to zero almost everywhere. -/
theorem ae_tendsto_dyadicBlockSup_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : ℕ → Ω → ℝ)
    (hS_meas : ∀ n, Measurable (S n))
    (hS_nonneg : ∀ n ω, 0 ≤ S n ω)
    (hMoment : ∀ n, ∫⁻ ω, ENNReal.ofReal ((S n ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => S n ω) atTop (𝓝 0) := by
  have hThresholds := ae_forall_eventually_dyadicBlockSup_small
    S hS_meas hS_nonneg hMoment
  filter_upwards [hThresholds] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrec : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨r, hr⟩ := Metric.tendsto_atTop.mp hrec ε hε
  have hSmall : 1 / (r + 1 : ℝ) < ε := by
    have := hr r le_rfl
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) + 1)] using this
  obtain ⟨N, hN⟩ := hω r
  refine ⟨N, fun n hn => ?_⟩
  have hBound : S n ω ≤ 1 / (r + 1 : ℝ) := hN n hn
  simpa [Real.dist_eq, abs_of_nonneg (hS_nonneg n ω)] using
    lt_of_le_of_lt hBound hSmall

end ProSto.Brownian
