import ProSto.Exams.SourceV2Partiel2627Ex5bMartingaleCLTSteps

/-!
# Partiel 2026–2027, exercise « TLC martingale avec variance limite aléatoire » (part b, 2)

Source: `partiel-prosto-2026-2027.tex`, solution of question 7, lines 912–913:
"Il s'agit de la convergence stable de `M_n/a_n` vers le noyau gaussien `N(0,V)` relativement à
`ℱ_0`."

* `StablyTendsto P 𝒢 X κ` is the usual definition of stable convergence of real random variables
  `X_n` towards a kernel `κ : Ω → Measure ℝ` relative to a sub-σ-algebra `𝒢`: for every bounded
  `𝒢`-measurable real `Y` and every bounded continuous `f : ℝ → ℝ`,
  `E(Y f(X_n)) → E(Y ∫ f dκ(ω))`.
* `gaussKernel V ω = N(0, V(ω))` (`gaussianReal 0 (V ω).toNNReal`; `V ≥ 0` a.s., so `toNNReal`
  only affects a null set).
* `sol_q7_stable`: `M_n/a_n` converges stably to `N(0,V)` relative to `ℱ_0`. It is derived from
  the characteristic-function statement of question 7 (`q7_limit_real`) by a weighted Lévy
  continuity argument (for `Y ≥ 0`, `E(Y ·)/E(Y)` is a probability measure; the limit law is the
  Gaussian mixture `∫ N(0,V) dQ`), then `Y = Y⁺ - Y⁻`.
-/

open MeasureTheory Filter ProbabilityTheory Complex
open scoped ENNReal Topology NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section
namespace ProSto.Exams.P2627Ex5

open ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Stable convergence of `X_n` towards the kernel `κ`, relative to the σ-algebra `𝒢`. -/
def StablyTendsto (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (X : ℕ → Ω → ℝ)
    (κ : Ω → Measure ℝ) : Prop :=
  ∀ Y : Ω → ℝ, StronglyMeasurable[𝒢] Y → (∃ c, ∀ᵐ ω ∂P, |Y ω| ≤ c) → ∀ f : ℝ →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, Y ω * f (X n ω) ∂P) atTop (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂P))

/-- The Gaussian kernel `ω ↦ N(0, V(ω))`. -/
def gaussKernel (V : Ω → ℝ) (ω : Ω) : Measure ℝ := gaussianReal 0 (V ω).toNNReal

theorem sq_sqrt_eq_toNNReal (v : ℝ) : (Real.sqrt v) ^ 2 = ((v.toNNReal : ℝ≥0) : ℝ) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]
  · rw [Real.sqrt_eq_zero'.mpr hv.le, Real.toNNReal_of_nonpos hv.le]; simp

theorem gaussianReal_map_sqrt (v : ℝ) :
    (gaussianReal 0 1).map (fun z => Real.sqrt v * z) = gaussianReal 0 v.toNNReal := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [sq_sqrt_eq_toNNReal]

theorem integral_gaussKernel (f : ℝ →ᵇ ℝ) (v : ℝ) :
    ∫ x, f x ∂(gaussianReal 0 v.toNNReal) = ∫ z, f (Real.sqrt v * z) ∂(gaussianReal 0 1) := by
  rw [← gaussianReal_map_sqrt, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]

/-- Lévy's continuity theorem towards a Gaussian mixture: if
`E_Q e^{iuX_n} → E_Q e^{-u²W/2}` for all `u`, then `E_Q f(X_n) → E_Q ∫ f dN(0,W)` for every
bounded continuous `f`. -/
theorem mixture_tendsto {Q : Measure Ω} [IsProbabilityMeasure Q] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (W : Ω → ℝ) (hW : Measurable W)
    (hcf : ∀ u : ℝ, Tendsto (fun n => ∫ ω, cexp ((u * X n ω : ℝ) * I) ∂Q) atTop
      (𝓝 (∫ ω, (Real.exp (-(u ^ 2 * ((W ω).toNNReal : ℝ) / 2)) : ℂ) ∂Q)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂Q) atTop
      (𝓝 (∫ ω, ∫ x, f x ∂(gaussianReal 0 (W ω).toNNReal) ∂Q)) := by
  set γ := gaussianReal 0 1
  set L : Ω × ℝ → ℝ := fun p => Real.sqrt (W p.1) * p.2 with hLdef
  have hL : Measurable L :=
    (Real.continuous_sqrt.measurable.comp (hW.comp measurable_fst)).mul measurable_snd
  have hTD : TendstoInDistribution X atTop L (fun _ => Q) (Q.prod γ) := by
    apply TendstoInDistribution.of_tendsto_charFun (fun n => (hX n).aemeasurable) hL.aemeasurable
    intro u
    have hl : ∀ n, charFun (Q.map (X n)) u = ∫ ω, cexp ((u * X n ω : ℝ) * I) ∂Q := by
      intro n
      rw [charFun_apply_real, integral_map (hX n).aemeasurable (by fun_prop)]
      congr 1; funext ω; push_cast; ring_nf
    have hr : charFun ((Q.prod γ).map L) u =
        ∫ ω, (Real.exp (-(u ^ 2 * ((W ω).toNNReal : ℝ) / 2)) : ℂ) ∂Q := by
      rw [charFun_apply_real, integral_map hL.aemeasurable (by fun_prop)]
      have hint : Integrable (fun p : Ω × ℝ => cexp (↑u * ↑(L p) * I)) (Q.prod γ) := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun p => ?_)
        rw [show (u : ℂ) * (L p : ℂ) * I = ((u * L p : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [integral_prod _ hint]
      congr 1; funext ω
      have e : (fun z : ℝ => cexp (↑u * ↑(L (ω, z)) * I)) =
          fun z : ℝ => cexp (((u * Real.sqrt (W ω) : ℝ) : ℂ) * (z : ℂ) * I) := by
        funext z; simp only [L]; push_cast; ring_nf
      rw [e, ← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
      congr 1
      rw [← sq_sqrt_eq_toNNReal (W ω)]
      push_cast; ring
    rw [funext hl, hr]
    exact hcf u
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hX n).aemeasurable) hL.aemeasurable).mp hTD f
  have hlim : ∫ p, f (L p) ∂(Q.prod γ) =
      ∫ ω, ∫ x, f x ∂(gaussianReal 0 (W ω).toNNReal) ∂Q := by
    have hint : Integrable (fun p => f (L p)) (Q.prod γ) :=
      (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hL).aestronglyMeasurable
        (.of_forall fun p => f.norm_coe_le_norm _)
    rw [integral_prod _ hint]
    congr 1; funext ω; rw [integral_gaussKernel]
  rw [hlim] at this; exact this

section Main

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
  {a : ℕ → ℝ} {V : Ω → ℝ}

/-- Stable convergence tested against a nonnegative bounded `ℱ_0`-measurable `Y`. -/
theorem stable_nonneg (h : Setting P ℱ M a V) (Y : Ω → ℝ) (hYm : StronglyMeasurable[ℱ 0] Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) {c : ℝ} (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ c) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, Y ω * f (M n ω / a n) ∂P) atTop
      (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(gaussKernel V ω) ∂P)) := by
  have hYm' : Measurable Y := (hYm.mono (ℱ.le 0)).measurable
  have hYint : Integrable Y P := (integrable_const c).mono' hYm'.aestronglyMeasurable
    (by filter_upwards [hYb] with ω hω; rwa [Real.norm_eq_abs])
  by_cases hm0 : ∫ ω, Y ω ∂P = 0
  · have hY0' : Y =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg (fun ω => hY0 ω) hYint).mp hm0
    have hz : ∀ g : Ω → ℝ, ∫ ω, Y ω * g ω ∂P = 0 := fun g =>
      integral_eq_zero_of_ae (by filter_upwards [hY0'] with ω hω; simp [hω])
    have e1 : (fun n => ∫ ω, Y ω * f (M n ω / a n) ∂P) = fun _ => 0 := funext fun n => hz _
    have e2 : ∫ ω, Y ω * ∫ x, f x ∂(gaussKernel V ω) ∂P = 0 := hz _
    rw [e1, e2]; exact tendsto_const_nhds
  have hm : 0 < ∫ ω, Y ω ∂P := lt_of_le_of_ne (integral_nonneg hY0) (Ne.symm hm0)
  set m := ∫ ω, Y ω ∂P with hmdef
  set w : Ω → ℝ≥0 := fun ω => (Y ω / m).toNNReal
  have hw : Measurable w := (hYm'.div_const m).real_toNNReal
  set Q := P.withDensity (fun ω => (w ω : ℝ≥0∞))
  have hQprob : IsProbabilityMeasure Q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have : ∫⁻ ω, (w ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, Y ω / m ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hYint.div_const m)
        (.of_forall fun ω => div_nonneg (hY0 ω) hm.le)]
      rfl
    rw [this, integral_div, div_self hm.ne', ENNReal.ofReal_one]
  have := hQprob
  have hQ : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : Ω → E), ∫ ω, g ω ∂Q = (1 / m) • ∫ ω, Y ω • g ω ∂P := by
    intro E _ _ _ g
    rw [integral_withDensity_eq_integral_smul hw, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [NNReal.smul_def, smul_smul]
    congr 1
    simp only [w, Real.coe_toNNReal _ (div_nonneg (hY0 ω) hm.le)]
    ring
  have hX : ∀ n, Measurable (fun ω => M n ω / a n) := fun n => (h.measurable_M n).div_const _
  have hcf : ∀ u : ℝ, Tendsto (fun n => ∫ ω, cexp ((u * (M n ω / a n) : ℝ) * I) ∂Q) atTop
      (𝓝 (∫ ω, (Real.exp (-(u ^ 2 * ((V ω).toNNReal : ℝ) / 2)) : ℂ) ∂Q)) := by
    intro u
    have e1 : (fun n => ∫ ω, cexp ((u * (M n ω / a n) : ℝ) * I) ∂Q) =
        fun n => (1 / m) • ∫ ω, (Y ω : ℂ) * cexp ((u * M n ω / a n : ℝ) * I) ∂P := by
      funext n; rw [hQ]
      refine congrArg (fun z : ℂ => (1 / m) • z) (integral_congr_ae (ae_of_all _ fun ω => ?_))
      dsimp only
      rw [Complex.real_smul, mul_div_assoc]
    have e2 : ∫ ω, (Real.exp (-(u ^ 2 * ((V ω).toNNReal : ℝ) / 2)) : ℂ) ∂Q =
        (1 / m) • ∫ ω, (Y ω : ℂ) * (Real.exp (-(u ^ 2 * V ω / 2)) : ℂ) ∂P := by
      rw [hQ]; refine congrArg (fun z : ℂ => (1 / m) • z) (integral_congr_ae ?_)
      filter_upwards [h.V_nonneg] with ω hω
      have hω' : 0 ≤ V ω := hω
      rw [Complex.real_smul, Real.coe_toNNReal _ hω']
    rw [e1, e2]
    exact (q7_limit_real h u Y hYm hYb).const_smul _
  have hmix := mixture_tendsto (Q := Q) (fun n ω => M n ω / a n) hX V h.measurable_V hcf f
  have e3 : ∀ g : Ω → ℝ, ∫ ω, Y ω * g ω ∂P = m * ∫ ω, g ω ∂Q := by
    intro g; rw [hQ]; simp only [smul_eq_mul]; field_simp
  have e4 : (fun n => ∫ ω, Y ω * f (M n ω / a n) ∂P) = fun n => m * ∫ ω, f (M n ω / a n) ∂Q :=
    funext fun n => e3 _
  have e5 : ∫ ω, Y ω * ∫ x, f x ∂(gaussKernel V ω) ∂P =
      m * ∫ ω, ∫ x, f x ∂(gaussianReal 0 (V ω).toNNReal) ∂Q := e3 _
  rw [e4, e5]; exact hmix.const_mul m

/-- **Solution of question 7, lines 912–913**: `M_n/a_n` converges stably towards the Gaussian
kernel `N(0,V)` relative to `ℱ_0`: for every bounded `ℱ_0`-measurable real `Y` and every bounded
continuous `f`, `E(Y f(M_n/a_n)) → E(Y ∫ f dN(0,V))`. -/
theorem sol_q7_stable (h : Setting P ℱ M a V) :
    StablyTendsto P (ℱ 0) (fun n ω => M n ω / a n) (gaussKernel V) := by
  intro Y hYm ⟨c, hYb⟩ f
  have hYm' : Measurable[ℱ 0] Y := hYm.measurable
  set Yp : Ω → ℝ := fun ω => max (Y ω) 0
  set Yn : Ω → ℝ := fun ω => max (-Y ω) 0
  have hpm : StronglyMeasurable[ℱ 0] Yp := (hYm'.max measurable_const).stronglyMeasurable
  have hnm : StronglyMeasurable[ℱ 0] Yn := (hYm'.neg.max measurable_const).stronglyMeasurable
  have hpb : ∀ᵐ ω ∂P, |Yp ω| ≤ c := by
    filter_upwards [hYb] with ω hω
    simp only [Yp]; rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hω) ((abs_nonneg _).trans hω)
  have hnb : ∀ᵐ ω ∂P, |Yn ω| ≤ c := by
    filter_upwards [hYb] with ω hω
    simp only [Yn]; rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans hω) ((abs_nonneg _).trans hω)
  have hp := stable_nonneg h Yp hpm (fun ω => le_max_right _ _) hpb f
  have hn := stable_nonneg h Yn hnm (fun ω => le_max_right _ _) hnb f
  have hYpm : Measurable Yp := (hpm.mono (ℱ.le 0)).measurable
  have hYnm : Measurable Yn := (hnm.mono (ℱ.le 0)).measurable
  have hint : ∀ (Z g : Ω → ℝ), Measurable Z → (∀ᵐ ω ∂P, |Z ω| ≤ c) → Measurable g →
      (∀ ω, |g ω| ≤ ‖f‖) → Integrable (fun ω => Z ω * g ω) P := by
    intro Z g hZ hZb hg hgb
    refine (integrable_const (c * ‖f‖)).mono' (hZ.mul hg).aestronglyMeasurable ?_
    filter_upwards [hZb] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hω (hgb ω) (abs_nonneg _) ((abs_nonneg _).trans hω)
  have hsplit : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ ‖f‖) →
      ∫ ω, Y ω * g ω ∂P = ∫ ω, Yp ω * g ω ∂P - ∫ ω, Yn ω * g ω ∂P := by
    intro g hg hgb
    rw [← integral_sub (hint Yp g hYpm hpb hg hgb) (hint Yn g hYnm hnb hg hgb)]
    congr 1; funext ω
    simp only [Yp, Yn]
    rcases le_total 0 (Y ω) with hy | hy
    · rw [max_eq_left hy, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hy, max_eq_left (by linarith)]; ring
  have hgn : ∀ n, Measurable (fun ω => f (M n ω / a n)) := fun n =>
    f.continuous.measurable.comp ((h.measurable_M n).div_const _)
  have hgb : ∀ n ω, |f (M n ω / a n)| ≤ ‖f‖ := fun n ω => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  have hGm : Measurable (fun ω => ∫ x, f x ∂(gaussKernel V ω)) := by
    have : (fun ω => ∫ x, f x ∂(gaussKernel V ω)) =
        fun ω => ∫ z, f (Real.sqrt (V ω) * z) ∂(gaussianReal 0 1) :=
      funext fun ω => integral_gaussKernel f (V ω)
    rw [this]
    exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : Ω × ℝ => f (Real.sqrt (V p.1) * p.2))
      ((f.continuous.measurable.comp ((Real.continuous_sqrt.measurable.comp
        (h.measurable_V.comp measurable_fst)).mul measurable_snd)).stronglyMeasurable)).measurable
  have hGb : ∀ ω, |∫ x, f x ∂(gaussKernel V ω)| ≤ ‖f‖ := fun ω => by
    rw [← Real.norm_eq_abs]
    have : IsProbabilityMeasure (gaussKernel V ω) := by unfold gaussKernel; infer_instance
    exact (norm_integral_le_of_norm_le_const (.of_forall fun x => f.norm_coe_le_norm x)).trans
      (by simp)
  rw [show (fun n => ∫ ω, Y ω * f (M n ω / a n) ∂P) = fun n =>
      ∫ ω, Yp ω * f (M n ω / a n) ∂P - ∫ ω, Yn ω * f (M n ω / a n) ∂P from
      funext fun n => hsplit _ (hgn n) (hgb n), hsplit _ hGm hGb]
  exact hp.sub hn

end Main

end ProSto.Exams.P2627Ex5
