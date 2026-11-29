import ProSto.Basics.StableDomainOfAttractionTruncatedSecondMomentReal
import ProSto.Basics.StableDomainOfAttractionScaledTails

/-! Uniform small-jump second-moment control derived from the original
regularly varying law. No truncated-moment or Lindeberg contract is an
input. The alpha-one and one-sided cases remain included. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableDomainScaledSmallSecondMoment (μ : Measure ℝ) (a : ℕ → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)/(a n)^2*stableDomainTruncatedSecondMoment μ (δ*a n)

theorem stableDomain_small_second_moment_upper_limits (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ U : ℕ → ℝ,
      (∀ n, stableDomainScaledSmallSecondMoment μ a δ n ≤ U n) ∧
      Tendsto U atTop (𝓝 (C*δ^(2-α))) := by
  obtain ⟨R₀,hR₀,hstep⟩ := stableDomain_dyadic_tail_step μ h
  let c := stableDomainDyadicTailConstant α
  have hc : 0 < c := lt_trans (by norm_num)
    (stableDomainDyadicTailConstant_bounds h.alpha_pos h.alpha_lt_two).1
  have hc4 : c < 4 := (stableDomainDyadicTailConstant_bounds h.alpha_pos h.alpha_lt_two).2
  have hd : 0 < 1-c/4 := by linarith
  refine ⟨c/(1-c/4),div_pos hc hd,fun δ hδ => ?_⟩
  let U : ℕ → ℝ := fun n =>
    4*R₀^2*((n : ℝ)/(a n)^2)+(c/(1-c/4))*δ^2*((n : ℝ)*stableDomainAbsoluteTail μ (δ*a n))
  refine ⟨U,?_,?_⟩
  · intro n
    have hm := stableDomain_truncated_second_moment_real_bound μ (δ*a n) R₀ c
      (mul_pos hδ (ha.positive n)) (lt_of_lt_of_le (by norm_num) hR₀) hc.le hc4
      (fun y hy => (hstep y hy).2)
    have hh := mul_le_mul_of_nonneg_left hm
      (div_nonneg (Nat.cast_nonneg n) (sq_nonneg (a n)))
    apply hh.trans_eq
    dsimp [U]
    field_simp [(ha.positive n).ne',hd.ne']
    <;> ring
  · have hcore := (stableDomain_normalization_core_negligible μ h a ha).const_mul (4*R₀^2)
    have htail := (stableDomain_scaled_tail_limit μ h a ha δ hδ).const_mul
      ((c/(1-c/4))*δ^2)
    have he : (c/(1-c/4))*δ^2*δ^(-α) = (c/(1-c/4))*δ^(2-α) := by
      rw [mul_assoc,← rpow_natCast δ 2,← rpow_add hδ]
      congr 1
    have hh := hcore.add htail
    simpa only [U,mul_zero,zero_add,he] using hh

theorem stableDomain_small_jump_second_moment_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      ∀ᶠ n : ℕ in atTop, stableDomainScaledSmallSecondMoment μ a δ' n ≤ η := by
  obtain ⟨C,hC,hupper⟩ := stableDomain_small_second_moment_upper_limits μ h a ha
  let d : ℕ → ℝ := fun m => 1/((m : ℝ)+1)
  have hdpos (m : ℕ) : 0 < d m := by dsimp [d]; positivity
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hβ : 0 < 2-α := sub_pos.mpr h.alpha_lt_two
  have hr : Tendsto (fun m => C*(d m)^(2-α)) atTop (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const hβ.le).tendsto 0).comp hdlim
    simpa only [Function.comp_def,zero_rpow hβ.ne',mul_zero] using hh.const_mul C
  obtain ⟨m,hm⟩ := (hr.eventually (eventually_lt_nhds hη)).exists
  refine ⟨d m,hdpos m,?_,fun δ' hδ' hδδ' => ?_⟩
  · dsimp [d]
    apply (div_le_one (by positivity)).mpr
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · obtain ⟨U,hbound,hU⟩ := hupper (d m) (hdpos m)
    filter_upwards [hU.eventually (eventually_lt_nhds hm)] with n hn
    have hM := stableDomainTruncatedSecondMoment_mono μ
      (mul_pos hδ' (ha.positive n)).le
      (mul_le_mul_of_nonneg_right hδδ' (ha.positive n).le)
    have hs := mul_le_mul_of_nonneg_left hM
      (div_nonneg (Nat.cast_nonneg n) (sq_nonneg (a n)))
    exact hs.trans ((hbound n).trans hn.le)

end ProSto.Basics
