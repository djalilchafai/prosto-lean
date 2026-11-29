import ProSto.Martingales.DoobPositiveSupermartingaleConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Monotone convergence of the increasing part in `doobsurmartpos`

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1737–1748.
The decomposition and `M₀=A₀=0` give `E[A_n]=E[Y_n−Y₀]≤1`; monotone
convergence then gives a finite-integral limit and almost-sure finiteness of
`A∞`. We represent the nonnegative limit in `ENNReal` and take its `toReal`
representative on the full-measure set where it is finite.

The decomposition, martingale, predictability/adaptation, monotonicity and
`0≤Y≤1` assumptions are explicit inputs, corresponding to the source's Doob
decomposition. This module does not prove that decomposition from a given
submartingale.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- The extended nonnegative limit of the increasing Doob component. -/
noncomputable def doobPositiveAInfinity
    {Ω : Type*} (A : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (A n ω)

/-- The expectation bound and the source's monotone-convergence conclusion
for the increasing Doob component. -/
theorem doobPositiveSupermartingale_increasingPart_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y M A : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hAadapted : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)))
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYadapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ k ω, A k ω ≤ A (k + 1) ω)
    (hYrange : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ 1) :
    (∀ n, 0 ≤ ∫ ω, A n ω ∂μ ∧ ∫ ω, A n ω ∂μ ≤ 1) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop
      (𝓝 ((doobPositiveAInfinity A ω).toReal))) ∧
    Integrable (fun ω => (doobPositiveAInfinity A ω).toReal) μ ∧
    ∫ ω, (doobPositiveAInfinity A ω).toReal ∂μ ≤ 1 := by
  classical
  have hYmeas (n : ℕ) : StronglyMeasurable[ℱ n] (Y n) := hYadapted n
  have hYL2 (n : ℕ) : MemLp (Y n) 2 μ := by
    have hYBound : ∀ᵐ ω ∂μ, ‖Y n ω‖ ≤ 1 := by
      filter_upwards with ω
      rcases hYrange n ω with ⟨hlo, hhi⟩
      exact (abs_le.mpr ⟨by linarith [hlo], hhi⟩)
    exact MemLp.of_bound (μ := μ) (p := 2)
      ((hYmeas n).mono (ℱ.le n)).aestronglyMeasurable 1 hYBound
  have hYint (n : ℕ) : Integrable (Y n) μ :=
    (hYL2 n).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hAeq (n : ℕ) : A n = fun ω => Y n ω - Y 0 ω - M n ω := by
    funext ω
    have h := hDecomp n ω
    linarith
  have hAint (n : ℕ) : Integrable (A n) μ := by
    rw [hAeq n]
    exact ((hYint n).sub (hYint 0)).sub (hM.integrable n)
  have hMexpect (n : ℕ) : ∫ ω, M n ω ∂μ = 0 := by
    have hCE := hM.condExp_ae_eq (show 0 ≤ n by omega)
    calc
      ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le 0)
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae hCE
      _ = 0 := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hM0)]
        simp
  have hExpectation (n : ℕ) :
      0 ≤ ∫ ω, A n ω ∂μ ∧ ∫ ω, A n ω ∂μ ≤ 1 := by
    have hA_nonneg : ∀ ω, 0 ≤ A n ω := by
      intro ω
      induction n with
      | zero => simp [hA0]
      | succ k ih => exact le_trans ih (hAmono k ω)
    have hAintNonneg : 0 ≤ ∫ ω, A n ω ∂μ := integral_nonneg_of_ae
      (Filter.Eventually.of_forall hA_nonneg)
    have hYupper : ∫ ω, Y n ω ∂μ ≤ 1 := by
      calc
        ∫ ω, Y n ω ∂μ ≤ ∫ ω, (1 : ℝ) ∂μ :=
          integral_mono_ae (hYint n) (integrable_const 1)
            (Filter.Eventually.of_forall fun ω => (hYrange n ω).2)
        _ = 1 := by simp
    have hY0nonneg : 0 ≤ ∫ ω, Y 0 ω ∂μ :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω => (hYrange 0 ω).1)
    have hAIntegral :
        ∫ ω, A n ω ∂μ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        congrFun (hAeq n) ω)]
      calc
        ∫ ω, Y n ω - Y 0 ω - M n ω ∂μ =
            (∫ ω, Y n ω - Y 0 ω ∂μ) - ∫ ω, M n ω ∂μ :=
          integral_sub ((hYint n).sub (hYint 0)) (hM.integrable n)
        _ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
          rw [integral_sub (hYint n) (hYint 0), hMexpect n]
          ring
    exact ⟨hAintNonneg, by rw [hAIntegral]; linarith⟩
  have hA_nonneg (n : ℕ) (ω : Ω) : 0 ≤ A n ω := by
    induction n with
    | zero => simp [hA0]
    | succ n ih => exact le_trans ih (hAmono n ω)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (A n ω)
  have hfMeas (n : ℕ) : Measurable (f n) := by
    have hAmeas : Measurable (A n) := by
      cases n with
      | zero =>
          have hzero : A 0 = fun _ : Ω => (0 : ℝ) := by
            funext ω
            exact hA0 ω
          simp [hzero]
      | succ n => exact ((hAadapted n).mono (ℱ.le n)).measurable
    exact ENNReal.measurable_ofReal.comp hAmeas
  have hfMono : Monotone f := by
    intro i j hij ω
    exact ENNReal.ofReal_le_ofReal (monotone_nat_of_le_succ
      (fun k => hAmono k ω) hij)
  have hfTendsto (ω : Ω) :
      Tendsto (fun n => f n ω) atTop (𝓝 (doobPositiveAInfinity A ω)) := by
    exact tendsto_atTop_iSup (fun i j hij => hfMono hij ω)
  have hMCT : Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop
      (𝓝 (∫⁻ ω, doobPositiveAInfinity A ω ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hfMeas n).aemeasurable)
      (Filter.Eventually.of_forall fun ω => fun i j hij => hfMono hij ω)
      (Filter.Eventually.of_forall hfTendsto)
  have hfIntegralBound (n : ℕ) : ∫⁻ ω, f n ω ∂μ ≤ 1 := by
    have hA_nonneg_ae : 0 ≤ᵐ[μ] fun ω => A n ω :=
      Filter.Eventually.of_forall (hA_nonneg n)
    calc
      ∫⁻ ω, f n ω ∂μ = ENNReal.ofReal (∫ ω, A n ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hAint n) hA_nonneg_ae).symm
      _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (hExpectation n).2
  have hALimitIntegral : ∫⁻ ω, doobPositiveAInfinity A ω ∂μ ≤ 1 :=
    le_of_tendsto hMCT (Filter.Eventually.of_forall hfIntegralBound)
  have hALimitMeas : Measurable (doobPositiveAInfinity A) := by
    unfold doobPositiveAInfinity
    exact Measurable.iSup fun n => hfMeas n
  have hALimitFinite : ∀ᵐ ω ∂μ, doobPositiveAInfinity A ω < ∞ :=
    ae_lt_top hALimitMeas (ne_of_lt (lt_of_le_of_lt hALimitIntegral (by norm_num)))
  have hALimitRealMeas :
      Measurable (fun ω => (doobPositiveAInfinity A ω).toReal) :=
    ENNReal.measurable_toReal.comp hALimitMeas
  have hALimitNonneg : 0 ≤ᵐ[μ] fun ω => (doobPositiveAInfinity A ω).toReal := by
    filter_upwards with ω
    exact ENNReal.toReal_nonneg
  have hALimitEmbeddingEq :
      (fun ω => ENNReal.ofReal (doobPositiveAInfinity A ω).toReal) =ᵐ[μ]
        doobPositiveAInfinity A := by
    filter_upwards [hALimitFinite] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hALimitRealInt : Integrable
      (fun ω => (doobPositiveAInfinity A ω).toReal) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      hALimitRealMeas.aestronglyMeasurable hALimitNonneg).1
    apply ne_of_lt
    have hLintegralEq := lintegral_congr_ae hALimitEmbeddingEq
    rw [hLintegralEq]
    exact lt_of_le_of_lt hALimitIntegral (by norm_num)
  have hALimitRealBound : ∫ ω, (doobPositiveAInfinity A ω).toReal ∂μ ≤ 1 := by
    have hRealEq :
        ENNReal.ofReal (∫ ω, (doobPositiveAInfinity A ω).toReal ∂μ) =
          ∫⁻ ω, ENNReal.ofReal (doobPositiveAInfinity A ω).toReal ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hALimitRealInt hALimitNonneg
    have hENNBound :
        ∫⁻ ω, ENNReal.ofReal (doobPositiveAInfinity A ω).toReal ∂μ ≤ 1 := by
      rw [lintegral_congr_ae hALimitEmbeddingEq]
      exact hALimitIntegral
    have hRealBound := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
      (le_trans (le_of_eq hRealEq) hENNBound)
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hALimitNonneg), ENNReal.toReal_one] at hRealBound
  have hRealConverges : ∀ᵐ ω ∂μ,
      Tendsto (fun n => A n ω) atTop
        (𝓝 ((doobPositiveAInfinity A ω).toReal)) := by
    filter_upwards [hALimitFinite] with ω hfinite
    have hToReal := (ENNReal.tendsto_toReal hfinite.ne).comp (hfTendsto ω)
    apply hToReal.congr'
    filter_upwards with n
    simp [f, ENNReal.toReal_ofReal (hA_nonneg n ω)]
  exact ⟨hExpectation, hRealConverges, hALimitRealInt, hALimitRealBound⟩

end ProSto.Martingales
