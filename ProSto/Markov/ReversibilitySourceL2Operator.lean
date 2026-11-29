import ProSto.Markov.ReversibilitySourceJointMeasure

/-! The actual bounded complex linear operator on the L2 quotient. Its
values are the original row integrals; well-definedness is derived from
the invariant marginal rather than from pointwise equivalence assumptions. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceComplexKernelAverage_congr_ae (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K)
    {f g : E → ℂ} (hfg : f =ᵐ[μ] g) :
    sourceComplexKernelAverage K f =ᵐ[μ] sourceComplexKernelAverage K g := by
  have hp := (sourceReversibleJointMeasure_snd μ K hK hb).quasiMeasurePreserving.ae_eq_comp hfg
  have hr := Measure.ae_ae_of_ae_compProd hp
  filter_upwards [hr] with x hx
  exact integral_congr_ae hx

theorem sourceComplexKernelAverage_add_ae (μ : Measure E)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hi : ∀ y, ∑' x, μ {x} * K x y = μ {y})
    (f g : E → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    sourceComplexKernelAverage K (f+g) =ᵐ[μ]
      sourceComplexKernelAverage K f + sourceComplexKernelAverage K g := by
  filter_upwards [sourceInvariant_memLp_rows_ae μ K hi f hf,
    sourceInvariant_memLp_rows_ae μ K hi g hg] with x hfx hgx
  haveI := sourceKernelRowMeasure_probability K hK x
  exact integral_add (hfx.integrable (by norm_num)) (hgx.integrable (by norm_num))

theorem sourceComplexKernelAverage_smul (K : E → E → ℝ≥0∞) (c : ℂ) (f : E → ℂ) :
    sourceComplexKernelAverage K (c • f) = c • sourceComplexKernelAverage K f := by
  funext x
  exact integral_smul c f

def sourceComplexL2Action (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (sourceComplexKernelAverage_memLp μ K hK
    (sourceDetailedBalance_measure_invariant μ K hK hb) f (Lp.memLp f)).1.toLp
      (sourceComplexKernelAverage K f)

theorem sourceComplexL2Action_coe (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) (f : Lp ℂ 2 μ) :
    (sourceComplexL2Action μ K hK hb f : E → ℂ) =ᵐ[μ] sourceComplexKernelAverage K f :=
  MemLp.coeFn_toLp _

def sourceComplexL2LinearMap (μ : Measure E) [SFinite μ] (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := sourceComplexL2Action μ K hK hb
  map_add' f g := by
    apply Lp.ext
    have hin := sourceComplexKernelAverage_congr_ae μ K hK hb (Lp.coeFn_add f g)
    have ha := sourceComplexKernelAverage_add_ae μ K hK
      (sourceDetailedBalance_measure_invariant μ K hK hb) f g (Lp.memLp f) (Lp.memLp g)
    filter_upwards [sourceComplexL2Action_coe μ K hK hb (f+g),
      sourceComplexL2Action_coe μ K hK hb f, sourceComplexL2Action_coe μ K hK hb g,
      Lp.coeFn_add (sourceComplexL2Action μ K hK hb f) (sourceComplexL2Action μ K hK hb g),
      hin, ha] with x hsum hf hg hout hin ha
    simpa only [Pi.add_apply, hsum, hf, hg, hout, hin] using ha
  map_smul' c f := by
    apply Lp.ext
    have hin := sourceComplexKernelAverage_congr_ae μ K hK hb (Lp.coeFn_smul c f)
    filter_upwards [sourceComplexL2Action_coe μ K hK hb (c • f),
      sourceComplexL2Action_coe μ K hK hb f,
      Lp.coeFn_smul c (sourceComplexL2Action μ K hK hb f), hin] with x hcf hf hout hin
    simp only [RingHom.id_apply]
    rw [hcf, hout, hin, sourceComplexKernelAverage_smul]
    exact congrArg (fun z : ℂ => c • z) hf.symm

theorem sourceComplexL2_norm_sq (μ : Measure E) (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  simp only [inner_self_eq_norm_sq_to_K]
  apply integral_congr_ae
  filter_upwards with x
  change (((‖f x‖ : ℝ) : ℂ)^2).re = ‖f x‖^2
  simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem sourceComplexL2Action_norm_le (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) (f : Lp ℂ 2 μ) :
    ‖sourceComplexL2Action μ K hK hb f‖ ≤ ‖f‖ := by
  have h := (sourceComplexKernelAverage_memLp μ K hK
    (sourceDetailedBalance_measure_invariant μ K hK hb) f (Lp.memLp f)).2
  have hf2 : Integrable (fun x => ‖f x‖^2) μ := (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hfinite : (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) ≠ ∞ :=
    ne_of_lt ((hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)).mp hf2.hasFiniteIntegral)
  have ht := ENNReal.toReal_mono hfinite h
  have hsq : ‖sourceComplexL2Action μ K hK hb f‖^2 ≤ ‖f‖^2 := by
    rw [sourceComplexL2_norm_sq, sourceComplexL2_norm_sq]
    have heq : (fun x => ‖(sourceComplexL2Action μ K hK hb f : E → ℂ) x‖^2) =ᵐ[μ]
        fun x => ‖sourceComplexKernelAverage K f x‖^2 := by
      filter_upwards [sourceComplexL2Action_coe μ K hK hb f] with x hx
      rw [hx]
    rw [integral_congr_ae heq]
    simpa only [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖sourceComplexKernelAverage K f x‖)
      (measurable_of_countable _).aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖) hf2.aestronglyMeasurable] using ht
  nlinarith [norm_nonneg f, norm_nonneg (sourceComplexL2Action μ K hK hb f)]

def sourceComplexL2Operator (μ : Measure E) [SFinite μ] (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (sourceComplexL2LinearMap μ K hK hb).mkContinuous 1 (by
    intro f
    change ‖sourceComplexL2Action μ K hK hb f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using sourceComplexL2Action_norm_le μ K hK hb f)

end ProSto.Markov
