import ProSto.Markov.SourceUniformReturnMomentMixing

/-! Uniform moments need not have integral order in the archived rate bound. -/
open MeasureTheory Filter ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem real_uniform_return_moment_mixing (K : E → E → ℝ) (hn : ∀ x y,0≤K x y)
    (hr : ∀ x,∑' y,K x y=1) (hi : RealKernelIrreducible K) (z : E)
    (aper : sourceKernelPeriod K z = 1) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (k : ℝ) (hk : 1≤k) :
    let Q := realKernelENN K
    let rows := sourcePeriodENN_rows K hn hr
    let M := ⨆ x, ∫⁻ ω, (optionNatToENNReal (actualFirstReturn x ω))^k ∂(canonicalSourceLawFrom Q rows x).measure
    M ≠ ⊤ → Finite E ∧ ∀ ν : Measure E, IsProbabilityMeasure ν →
      let d := fun n => sourceTotalVariation (sourceKernelLawMeasure Q ν n) μ
      Tendsto (fun n : ℕ => (n:ℝ)^k*d n) atTop (𝓝 0) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ => (n:ℝ)^k*d n) (fun _ => M.toReal) := by
  intro Q rows M hM
  have bounded (x : E) : canonicalMeanReturnTime Q rows x ≤ M := by
    refine (lintegral_mono fun ω => ENNReal.le_rpow_self_of_one_le ?_ hk).trans
      (le_iSup (fun y : E => ∫⁻ ω, (optionNatToENNReal (actualFirstReturn y ω))^k ∂(canonicalSourceLawFrom Q rows y).measure) x)
    have h := actualFirstReturn_isFirstHitFamily x ω
    cases e : actualFirstReturn x ω with
    | none => exact le_top
    | some t =>
      simp only [IsFirstHitTime,e] at h
      change (1:ℝ≥0∞) ≤ (t:ℝ≥0∞)
      exact_mod_cast (show 1≤t from h.1)
  have hm : uniformReturnMoment Q rows 1 ≠ ⊤ := by
    apply ne_top_of_le_ne_top hM (iSup_le _)
    intro x
    simpa only [pow_one,canonicalMeanReturnTime] using bounded x
  have finite := (uniform_return_moment_implies_polynomial_mixing K hn hr hi z aper μ inv 1 (by decide) hm).1
  refine ⟨finite,?_⟩
  letI := Fintype.ofFinite E
  obtain ⟨r,hp,ρ,hρ,hρ',_,rates⟩ := cv_aper_exp_fini_full_source_theorem K hn hr hi z aper
  intro ν hν d
  let j := ⌈k⌉₊
  have tq : Tendsto (fun n : ℕ => n/r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N*r,fun _ h => (Nat.le_div_iff_mul_le hp).mpr h⟩
  have limit := ((tendsto_pow_const_mul_const_pow_of_lt_one j hρ.le hρ').comp tq).const_mul ((2*r:ℝ)^j)
  simp only [mul_zero] at limit
  have pos (n) : 0≤d n := by
    let := sourceKernelLawMeasure_probability Q rows ν hν n
    change 0 ≤ sourceTotalVariation (sourceKernelLawMeasure Q ν n) μ
    rw [sourceTotalVariation_attained]
    exact abs_nonneg _
  have speed : Tendsto (fun n : ℕ => (n:ℝ)^k*d n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
    · exact Eventually.of_forall fun n => mul_nonneg (Real.rpow_nonneg (by positivity) _) (pos n)
    · filter_upwards [eventually_ge_atTop r] with n h
      have hq : 1≤n/r := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h)
      have bound : n ≤ (2*r)*(n/r) := by
        have := Nat.mod_lt n hp
        have := Nat.mod_add_div n r
        have : r≤r*(n/r) := by simpa using Nat.mul_le_mul_left r hq
        rw [Nat.mul_assoc,two_mul]
        omega
      have low : (n:ℝ)^k ≤ (n:ℝ)^j := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hp.trans_le h : 0<n)) (Nat.le_ceil _)
      have top : (n:ℝ)^j ≤ ((2*(r:ℝ))*((n/r:ℕ):ℝ))^j := by
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast bound) j
      change _ ≤ _ * (((n/r:ℕ):ℝ)^j*ρ^(n/r))
      rw [←mul_assoc,←mul_pow]
      exact mul_le_mul (low.trans top) ((rates μ inferInstance inv).1 ν hν n) (pos n) (by positivity)
  have posM := ENNReal.toReal_pos (one_pos.trans_le ((one_le_canonicalMeanReturnTime Q rows z).trans (bounded z))).ne' hM
  refine ⟨speed,Asymptotics.isBigO_iff.mpr ⟨1,?_⟩⟩
  filter_upwards [speed.norm.eventually_lt_const (by simpa using posM : ‖(0:ℝ)‖<M.toReal)] with n h
  simpa [Real.norm_eq_abs,abs_of_pos posM] using h.le
end ProSto.Markov
