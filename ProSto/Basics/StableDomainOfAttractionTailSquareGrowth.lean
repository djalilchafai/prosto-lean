import ProSto.Basics.StableDomainOfAttractionDyadicLowerTail

/-! The bounded-core scale is negligible for every actual tail domain
with alpha below two. This is derived from regular variation, rather than
postulated as an additional moment or normalization condition. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_tail_square_growth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    Tendsto (fun x : ℝ => x^2*stableDomainAbsoluteTail μ x) atTop atTop := by
  obtain ⟨R,hR,hstep⟩ := stableDomain_dyadic_tail_step μ h
  let c := stableDomainDyadicTailConstant α
  have hc1 : 1 < c := (stableDomainDyadicTailConstant_bounds h.alpha_pos h.alpha_lt_two).1
  have hc4 : c < 4 := (stableDomainDyadicTailConstant_bounds h.alpha_pos h.alpha_lt_two).2
  have hc : 0 < c := lt_trans (by norm_num) hc1
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hH : 0 < stableDomainAbsoluteTail μ R := (hstep R le_rfl).1
  let B := R^2*stableDomainAbsoluteTail μ R/c
  have hB : 0 < B := by dsimp [B]; positivity
  have hgeom : Tendsto (fun n : ℕ => (4/c)^n*B) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc).mpr hc4)).atTop_mul_const hB
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hgeom.eventually_ge_atTop M)
  apply eventually_atTop.mpr
  refine ⟨(2 : ℝ)^N*R,fun x hx => ?_⟩
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^N := one_le_pow₀ (by norm_num)
  have hRx : R ≤ x := (by nlinarith : R ≤ (2 : ℝ)^N*R).trans hx
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near ((one_le_div hRp).mpr hRx)
    (by norm_num : (1 : ℝ) < 2)
  have hlo' : (2 : ℝ)^k*R ≤ x := (le_div_iff₀ hRp).mp hlo
  have hhi' : x < (2 : ℝ)^(k+1)*R := (div_lt_iff₀ hRp).mp hhi
  have hNk : N ≤ k := by
    by_contra hn
    have hkn : k+1 ≤ N := by omega
    have hh : (2 : ℝ)^(k+1) ≤ (2 : ℝ)^N :=
      (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)) hkn
    nlinarith
  exact (hN k hNk).trans (stableDomain_dyadic_tail_square_lower μ R c x hRp hc
    (fun y hy => (hstep y hy).2) k hlo' hhi'.le)

theorem stableDomain_normalization_core_negligible (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    Tendsto (fun n : ℕ => (n : ℝ)/(a n)^2) atTop (𝓝 0) := by
  have hh := ha.tail_scale.div_atTop ((stableDomain_tail_square_growth μ h).comp ha.diverges)
  apply hh.congr'
  filter_upwards [ha.diverges.eventually h.absolute_tail_pos] with n hn
  dsimp only [Function.comp_def]
  field_simp [hn.ne',(ha.positive n).ne']

end ProSto.Basics
