import ProSto.Martingales.ContinuousLocalDyadicClockBorelCantelli

/-! Deterministic passage from the derived dyadic all-time envelopes to the
ratio limit on precisely the divergence event. Finite clocks are not silently
included in that event. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_before_clockLevel {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun t => A t ω)) (hm : Monotone (fun t => A t ω))
    (a : ℝ) (t : ℝ≥0) (ht : A t ω < a) :
    (t : WithTop ℝ≥0) ≤ brownianLevelHittingTime A a ω := by
  by_cases htop : brownianLevelHittingTime A a ω=∞
  · rw [htop]
    exact le_top
  · by_contra hbad
    have hh : brownianLevelHittingTime A a ω < (t : ℝ≥0∞) := lt_of_not_ge hbad
    have hval := brownianLevelHittingTime_hit A a ω hc htop
    have hr : (brownianLevelHittingTime A a ω).toNNReal ≤ t :=
      ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal htop).trans_le hh.le)
    exact (not_le_of_gt ht) (hval.symm.le.trans (hm hr))

lemma continuousLocal_dyadic_path_ratio {Ω : Type*} (M A : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hcA : Continuous (fun t => A t ω)) (hmA : Monotone (fun t => A t ω))
    (hdiv : sourceContinuousBracketDiverges A ω)
    (henv : ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, ∀ t : ℝ≥0,
      |stoppedProcess M (brownianLevelHittingTime A ((2 : ℝ)^(k+1))) t ω| <
        (1/(j+1 : ℝ))*(2 : ℝ)^k) :
    Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp (henv j)
  have hbase : (1 : ℝ) ≤ 2 := by norm_num
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^K := one_le_pow₀ hbase
  have he := hdiv.eventually (eventually_ge_atTop ((2 : ℝ)^K))
  filter_upwards [he] with t ht
  obtain ⟨k,hklo,hkhi⟩ := exists_nat_pow_near (hpow.trans ht) (by norm_num : (1 : ℝ) < 2)
  have hKk : K ≤ k := by
    by_contra hb
    have hkK : k+1 ≤ K := by omega
    have hle : (2 : ℝ)^(k+1) ≤ (2 : ℝ)^K := pow_le_pow_right₀ hbase hkK
    exact (not_lt_of_ge (ht.trans' hle)) hkhi
  have hstop : stoppedProcess M (brownianLevelHittingTime A ((2 : ℝ)^(k+1))) t ω=M t ω :=
    stoppedProcess_eq_of_le (continuousLocal_before_clockLevel A ω hcA hmA _ t hkhi)
  have hbound := hK k hKk t
  rw [hstop] at hbound
  have hδ : 0 < (1/(j+1 : ℝ)) := by positivity
  have hAt : 0 < A t ω := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2^k) hklo
  have hratio : |M t ω/A t ω| < 1/(j+1 : ℝ) := by
    rw [abs_div,abs_of_pos hAt]
    apply (div_lt_iff₀ hAt).2
    exact hbound.trans_le (mul_le_mul_of_nonneg_left hklo hδ.le)
  simpa only [Real.dist_eq,sub_zero] using hratio.trans hj

/-- The full ratio conclusion for a raw-continuous intrinsic pair, on its
actual bracket-divergence event. No convergence or maximal-envelope contract
is a premise; the envelope is derived from finite energy and Borel--Cantelli. -/
theorem continuousLocal_raw_intrinsic_divergence_slln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0) :
    ∀ᵐ ω ∂P, sourceContinuousBracketDiverges A ω →
      Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0) := by
  have he : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, ∀ t : ℝ≥0,
      |stoppedProcess M (brownianLevelHittingTime A ((2 : ℝ)^(k+1))) t ω| <
        (1/(j+1 : ℝ))*(2 : ℝ)^k :=
    ae_all_iff.2 (fun j => continuousLocal_dyadic_clock_eventually_bound hcomplete hA hcM hM0 hcA hA0
      (1/(j+1 : ℝ)) (by positivity))
  filter_upwards [he,hA.monotone_ae] with ω hω hm hdiv
  exact continuousLocal_dyadic_path_ratio M A ω (hcA ω) hm hdiv hω

end
end ProSto.Martingales
