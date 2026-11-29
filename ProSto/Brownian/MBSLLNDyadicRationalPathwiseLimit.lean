import ProSto.Brownian.MBSLLNDyadicRationalBorelCantelli
import ProSto.Brownian.MBSLLNDyadicPathwiseLimit

/-!
# Pathwise Brownian limit from the rational dyadic supremum

Source: `ch-brownien.tex:888–901`. This joins the reciprocal-threshold
Borel–Cantelli bounds to the Brownian path: on one event, the measurable
representatives agree with the rational suprema for every dyadic block, and
the paths are continuous. The rational supremum then controls every time in
the block, and the dyadic cover gives the limit along all real times.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Brownian

theorem ae_brownian_ratio_tendsto_zero_of_rational_block_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / (t : ℝ)) atTop (𝓝 0) := by
  have hBounds := ae_forall_eventually_dyadicRationalBlockSup_small hB
  have hRepresentatives : ∀ᵐ ω ∂P, ∀ n : ℕ,
      dyadicRationalBlockSupMeasurable hB n ω = dyadicRationalBlockSup B n ω := by
    rw [ae_all_iff]
    intro n
    exact dyadicRationalBlockSupMeasurable_ae_eq hB n
  filter_upwards [hB.cont, hBounds, hRepresentatives] with ω hPath hBounds hRepresentatives
  have hLimit : Tendsto (fun t : ℝ≥0 => B t ω / (t : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / η)
    have hrden : (1 / η) < (r + 1 : ℝ) := by
      exact lt_trans hr (by norm_num)
    have hε : 1 / (r + 1 : ℝ) < η := by
      have hrecip := one_div_lt_one_div_of_lt
        (by positivity : 0 < (1 / η : ℝ)) hrden
      simpa [one_div_one_div] using hrecip
    obtain ⟨N, hN⟩ := hBounds r
    refine ⟨(2 : ℝ≥0) ^ (N + 1), ?_⟩
    intro t ht
    have ht_ge_one : 1 ≤ t := by
      have hone : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (N + 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)
      exact hone.trans ht
    obtain ⟨n, hlo, hhi⟩ := exists_dyadic_interval_cover t ht_ge_one
    have hn : N ≤ n := by
      by_contra hNn
      have hn' : n + 1 ≤ N := by omega
      have hpow_le : (2 : ℝ≥0) ^ (n + 1) ≤ (2 : ℝ≥0) ^ N :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn'
      have hpow_lt : (2 : ℝ≥0) ^ N < (2 : ℝ≥0) ^ (N + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℝ≥0) ^ N := pow_pos (by norm_num) _
        calc
          (2 : ℝ≥0) ^ N = (2 : ℝ≥0) ^ N * 1 := by simp
          _ < (2 : ℝ≥0) ^ N * 2 := mul_lt_mul_of_pos_left (by norm_num) hpos
      exact (not_lt_of_ge ht) (lt_of_le_of_lt (hhi.trans hpow_le) hpow_lt)
    have hsupBound : dyadicRationalBlockSup B n ω ≤
        ENNReal.ofReal ((1 / (r + 1 : ℝ)) ^ 2) := by
      rw [← hRepresentatives n]
      exact hN n hn
    have hcontrol := dyadicRationalBlockSup_controls_path B n ω hPath t
      ⟨hlo, hhi⟩
    have hratioENN : ENNReal.ofReal ((B t ω / (t : ℝ)) ^ 2) ≤
        ENNReal.ofReal ((1 / (r + 1 : ℝ)) ^ 2) := hcontrol.trans hsupBound
    have hratioSq : (B t ω / (t : ℝ)) ^ 2 ≤
        (1 / (r + 1 : ℝ)) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (1 / (r + 1 : ℝ)))).mp hratioENN
    have hepspos : 0 < 1 / (r + 1 : ℝ) := by positivity
    have hratioAbs : |B t ω / (t : ℝ)| ≤ 1 / (r + 1 : ℝ) :=
      (sq_le_sq₀ (abs_nonneg _) hepspos.le).mp (by simpa only [sq_abs] using hratioSq)
    simpa only [Real.dist_eq, sub_zero] using hratioAbs.trans_lt hε
  exact hLimit

end ProSto.Brownian
