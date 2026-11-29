import ProSto.Brownian.MBSLLNFullSourceTheorem
import ProSto.Brownian.LLIArbitraryInitialValue

/-! Source: the unnumbered assertions at ch-brownien.tex:842–846.
The strong law remains valid for arbitrary B₀, and its finite Lᵖ form holds
when B₀ belongs to that Lᵖ space. Centering is derived from the original
independent Gaussian increments; neither a law nor independence of B₀ is
added. All conclusions concern the original process on the original space. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ)

/-- The exact normal law in the source's unnumbered Brownian CLT observation.
Positive time is explicit; the totalized quotient at t=0 is not Gaussian(0,1). -/
theorem brownian_normalized_mean_hasLaw (hB : IsBrownianReal B P)
    (t : ℝ≥0) (ht : 0 < t) :
    HasLaw (fun ω => Real.sqrt (t:ℝ)*(B t ω/(t:ℝ))) (gaussianReal 0 1) P := by
  have htR : 0 < (t : ℝ) := ht
  let c : ℝ := Real.sqrt (t : ℝ) / (t : ℝ)
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have hv : v * t = 1 := by
    apply Subtype.ext
    change (Real.sqrt (t : ℝ) / (t : ℝ)) ^ 2 * (t : ℝ) = 1
    rw [div_pow, Real.sq_sqrt htR.le]
    field_simp
  have hs := gaussianReal_const_mul (hB.toIsPreBrownianReal.hasLaw_eval t) c
  change HasLaw (fun ω => c * B t ω) (gaussianReal (c * 0) (v * t)) P at hs
  rw [mul_zero, hv] at hs
  convert hs using 1
  ext ω
  dsimp [c]
  ring

theorem brownian_arbitraryInitial_ratio_ae
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω/(t:ℝ)) atTop (𝓝 0) := by
  have hcenter := lli_center_isBrownian hi hl hc
  have htime : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ae_brownian_ratio_tendsto_zero_of_rational_block_bounds hcenter] with ω hω
  have h0 : Tendsto (fun t : ℝ≥0 => B 0 ω/(t:ℝ)) atTop (𝓝 0) :=
    htime.const_div_atTop _
  have hh := hω.add h0
  simpa only [sub_div,sub_add_cancel,add_zero] using hh

theorem brownian_arbitraryInitial_ratio_lp
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (p : ℝ) (hp : 1 ≤ p) (h0 : MemLp (B 0) (ENNReal.ofReal p) P) :
    (∀ t : ℝ≥0, MemLp (fun ω => B t ω/(t:ℝ)) (ENNReal.ofReal p) P) ∧
    Tendsto (fun t : ℝ≥0 => lpNorm (fun ω => B t ω/(t:ℝ)) (ENNReal.ofReal p) P)
      atTop (𝓝 0) := by
  let C : ℝ≥0 → Ω → ℝ := fun t ω => B t ω-B 0 ω
  have hC : IsBrownianReal C P := lli_center_isBrownian hi hl hc
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have he (t : ℝ≥0) : (fun ω => B t ω/(t:ℝ)) =
      (fun ω => C t ω/(t:ℝ))+(fun ω => B 0 ω/(t:ℝ)) := by
    funext ω
    dsimp [C]
    ring
  have hinit (t : ℝ≥0) : MemLp (fun ω => B 0 ω/(t:ℝ)) (ENNReal.ofReal p) P := by
    simpa only [div_eq_mul_inv,mul_comm] using h0.const_mul ((t:ℝ)⁻¹)
  have hmem (t : ℝ≥0) : MemLp (fun ω => B t ω/(t:ℝ)) (ENNReal.ofReal p) P := by
    by_cases ht : t=0
    · subst t
      simp
    · rw [he t]
      exact (brownian_ratio_memLp hC t ht p hp0).add (hinit t)
  refine ⟨hmem,?_⟩
  have hinitnorm (t : ℝ≥0) : lpNorm (fun ω => B 0 ω/(t:ℝ)) (ENNReal.ofReal p) P =
      ‖(t:ℝ)⁻¹‖ * lpNorm (B 0) (ENNReal.ofReal p) P := by
    have heq : (fun ω => B 0 ω/(t:ℝ)) = ((t:ℝ)⁻¹ • B 0) := by
      ext ω
      simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [heq,lpNorm_const_smul]
    rfl
  have htime : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hinv : Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htime
  have hin : Tendsto (fun t : ℝ≥0 => ‖(t:ℝ)⁻¹‖ * lpNorm (B 0) (ENNReal.ofReal p) P)
      atTop (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using hinv.norm.mul_const (lpNorm (B 0) (ENNReal.ofReal p) P)
  have hliminit : Tendsto (fun t : ℝ≥0 => lpNorm (fun ω => B 0 ω/(t:ℝ)) (ENNReal.ofReal p) P)
      atTop (𝓝 0) := by
    simpa only [hinitnorm] using hin
  have hup (t : ℝ≥0) : lpNorm (fun ω => B t ω/(t:ℝ)) (ENNReal.ofReal p) P ≤
      lpNorm (fun ω => C t ω/(t:ℝ)) (ENNReal.ofReal p) P+
        lpNorm (fun ω => B 0 ω/(t:ℝ)) (ENNReal.ofReal p) P := by
    by_cases ht : t=0
    · subst t
      simp
    · rw [he t]
      exact lpNorm_add_le (brownian_ratio_memLp hC t ht p hp0) hq
  exact squeeze_zero (fun t => lpNorm_nonneg) hup
    (by simpa only [add_zero] using (brownian_ratio_lpNorm_tendsto_zero hC p hp0).add hliminit)

/-- The source prose extension, with independent initial-data requirements. -/
theorem MBSLLN_arbitrary_initial_source_theorem
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω/(t:ℝ)) atTop (𝓝 0)) ∧
    (∀ p : ℝ, 1 ≤ p → MemLp (B 0) (ENNReal.ofReal p) P →
      (∀ t : ℝ≥0, MemLp (fun ω => B t ω/(t:ℝ)) (ENNReal.ofReal p) P) ∧
      Tendsto (fun t : ℝ≥0 => lpNorm (fun ω => B t ω/(t:ℝ)) (ENNReal.ofReal p) P)
        atTop (𝓝 0)) := by
  exact ⟨brownian_arbitraryInitial_ratio_ae P B hi hl hc,
    fun p hp h0 => brownian_arbitraryInitial_ratio_lp P B hi hl hc p hp h0⟩

end ProSto.Brownian
