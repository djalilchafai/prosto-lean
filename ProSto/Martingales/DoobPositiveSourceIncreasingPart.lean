import ProSto.Martingales.DoobPositiveSourceDecompositionExpectation
import ProSto.Martingales.DoobSubmartingaleCompensator
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Monotone convergence for the source Doob compensator

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1737–1748.
This source-facing assembly obtains the finite-sum Doob decomposition of
`Y=f(X)`, uses its conditional-increment formula to get almost-sure
monotonicity of `A`, and applies monotone convergence to the finite expectation
bound. Unlike the lower-level stopped-energy interface, the monotonicity and
the range of `Y` are correctly kept almost sure.
-/

open Filter MeasureTheory
open scoped ENNReal Topology NNReal ProbabilityTheory

namespace ProSto.Martingales

/-- The source transform, its conditional-increment decomposition, and
monotone convergence yield `Aₙ ↑ A∞ < ∞` almost surely and `A∞ ∈ L¹`.
The decomposition is constructed from the submartingale, not postulated.
-/
theorem doobPositiveSource_increasingPart_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    ∃ A M : ℕ → Ω → ℝ,
      (∀ n ω, doobPositiveTransformReal f (X n ω) =
        doobPositiveTransformReal f (X 0 ω) + M n ω + A n ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop
        (𝓝 ((doobPositiveAInfinity A ω).toReal))) ∧
      Integrable (fun ω => (doobPositiveAInfinity A ω).toReal) μ ∧
      ∫ ω, (doobPositiveAInfinity A ω).toReal ∂μ ≤ 1 := by
  classical
  let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
  have hTransform := doobPositiveTransform_of_positive_supermartingale
    ℱ X hX hXpositive f hStrict hConvex
  have hYsub : Submartingale Y ℱ μ := hTransform.1
  have hYrange : ∀ n, 0 ≤ᵐ[μ] Y n ∧ Y n ≤ᵐ[μ] 1 := hTransform.2
  rcases hYsub with ⟨hYadapted, _, hYintegrable⟩
  have hYstrong : ∀ n, StronglyMeasurable[ℱ n] (Y n) := hYadapted
  obtain ⟨hA0, hM0, hAint, hAadapted, hMint, _, _, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ Y hYintegrable hYstrong
  let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Y
  let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
  have hAmonoAE : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) := by
    filter_upwards
      [doobPredictableCandidate_increasing_and_nonneg_ae ℱ Y hTransform.1]
      with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω.1
  have hAnonneg (n : ℕ) : 0 ≤ᵐ[μ] fun ω => A n ω := by
    filter_upwards [hAmonoAE] with ω hmono
    have h0 : A 0 ω = 0 := congrFun hA0 ω
    have := hmono (show 0 ≤ n by omega)
    simpa [h0] using this
  have hYmeas (n : ℕ) : StronglyMeasurable[ℱ n] (Y n) := hYadapted n
  have hYupper (n : ℕ) : ∫ ω, Y n ω ∂μ ≤ 1 := by
    calc
      ∫ ω, Y n ω ∂μ ≤ ∫ ω, (1 : ℝ) ∂μ :=
        integral_mono_ae (hYintegrable n) (integrable_const 1) (hYrange n).2
      _ = 1 := by simp
  have hY0nonneg : 0 ≤ ∫ ω, Y 0 ω ∂μ := integral_nonneg_of_ae (hYrange 0).1
  have hMexpect (n : ℕ) : ∫ ω, M n ω ∂μ = 0 := by
    have hCE := hMmart.condExp_ae_eq (show 0 ≤ n by omega)
    calc
      ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le 0)
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae hCE
      _ = 0 := by
        have hM0fun : M 0 = fun _ : Ω => (0 : ℝ) := hM0
        rw [integral_congr_ae (Filter.Eventually.of_forall
          fun ω => congrFun hM0fun ω)]
        simp
  have hIdentity (n : ℕ) :
      ∫ ω, A n ω ∂μ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
    have hPointwise : A n = fun ω => Y n ω - Y 0 ω - M n ω := by
      funext ω
      have := hDecomp n ω
      linarith
    calc
      ∫ ω, A n ω ∂μ = ∫ ω, Y n ω - Y 0 ω - M n ω ∂μ :=
        integral_congr_ae
          (Filter.Eventually.of_forall fun ω => congrFun hPointwise ω)
      _ = (∫ ω, Y n ω - Y 0 ω ∂μ) - ∫ ω, M n ω ∂μ :=
        integral_sub ((hYintegrable n).sub (hYintegrable 0)) (hMint n)
      _ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
        rw [integral_sub (hYintegrable n) (hYintegrable 0), hMexpect n]
        ring
  have hExpectation (n : ℕ) : ∫ ω, A n ω ∂μ ≤ 1 := by
    rw [hIdentity n]
    linarith [hYupper n, hY0nonneg]
  have hAadapted' (n : ℕ) : StronglyMeasurable[ℱ n] (A n) := by
    simpa [A, doobExistencePredictablePart] using hAadapted n
  have hAmeas (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (A n ω)) := by
    exact ENNReal.measurable_ofReal.comp ((hAadapted' n).mono (ℱ.le n)).measurable
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (A n ω)
  have hgMono : ∀ᵐ ω ∂μ, Monotone (fun n => g n ω) := by
    filter_upwards [hAmonoAE] with ω hmono
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (hmono hij)
  let Ainf : Ω → ℝ≥0∞ := fun ω => doobPositiveAInfinity A ω
  have hgTendsto (ω : Ω) (hω : Monotone (fun n => g n ω)) :
      Tendsto (fun n => g n ω) atTop (𝓝 (Ainf ω)) := by
    simpa [Ainf, doobPositiveAInfinity, g] using tendsto_atTop_iSup hω
  have hgLimitAE : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 (Ainf ω)) := by
    filter_upwards [hgMono] with ω hω
    exact hgTendsto ω hω
  have hMCT : Tendsto (fun n => ∫⁻ ω, g n ω ∂μ) atTop
      (𝓝 (∫⁻ ω, Ainf ω ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hAmeas n).aemeasurable) hgMono hgLimitAE
  have hLintegralEach (n : ℕ) : ∫⁻ ω, g n ω ∂μ ≤ 1 := by
    calc
      ∫⁻ ω, g n ω ∂μ = ENNReal.ofReal (∫ ω, A n ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hAint n) (hAnonneg n)).symm
      _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (hExpectation n)
  have hLintegralLimit : ∫⁻ ω, Ainf ω ∂μ ≤ 1 :=
    le_of_tendsto hMCT (Filter.Eventually.of_forall hLintegralEach)
  have hAinfMeas : Measurable Ainf := by
    have hAmeas' : Measurable (doobPositiveAInfinity A) := by
      unfold doobPositiveAInfinity
      exact Measurable.iSup fun n => hAmeas n
    simpa [Ainf] using hAmeas'
  have hAinfFinite : ∀ᵐ ω ∂μ, Ainf ω < ∞ :=
    ae_lt_top hAinfMeas (ne_of_lt (lt_of_le_of_lt hLintegralLimit (by norm_num)))
  have hAinfRealMeas : Measurable (fun ω => (Ainf ω).toReal) :=
    ENNReal.measurable_toReal.comp hAinfMeas
  have hAinfRealNonneg : 0 ≤ᵐ[μ] fun ω => (Ainf ω).toReal := by
    filter_upwards with ω
    exact ENNReal.toReal_nonneg
  have hEmbeddingEq : (fun ω => ENNReal.ofReal (Ainf ω).toReal) =ᵐ[μ] Ainf := by
    filter_upwards [hAinfFinite] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hAinfRealInt : Integrable (fun ω => (Ainf ω).toReal) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      hAinfRealMeas.aestronglyMeasurable hAinfRealNonneg).1
    apply ne_of_lt
    rw [lintegral_congr_ae hEmbeddingEq]
    exact lt_of_le_of_lt hLintegralLimit (by norm_num)
  have hAinfRealBound : ∫ ω, (Ainf ω).toReal ∂μ ≤ 1 := by
    have hRealEq := ofReal_integral_eq_lintegral_ofReal hAinfRealInt hAinfRealNonneg
    have hENNBound : ∫⁻ ω, ENNReal.ofReal (Ainf ω).toReal ∂μ ≤ 1 := by
      rw [lintegral_congr_ae hEmbeddingEq]
      exact hLintegralLimit
    have hRealBound := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
      (le_trans (le_of_eq hRealEq) hENNBound)
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hAinfRealNonneg),
      ENNReal.toReal_one] at hRealBound
  have hRealConverges : ∀ᵐ ω ∂μ,
      Tendsto (fun n => A n ω) atTop (𝓝 ((Ainf ω).toReal)) := by
    filter_upwards [hAinfFinite, hAmonoAE] with ω hfinite hmono
    have hToReal := (ENNReal.tendsto_toReal hfinite.ne).comp (hgTendsto ω (by
      intro i j hij
      exact ENNReal.ofReal_le_ofReal (hmono hij)))
    apply hToReal.congr'
    filter_upwards with n
    have hAnNonneg : 0 ≤ A n ω := by
      have h := hmono (show 0 ≤ n by omega)
      change A 0 ω ≤ A n ω at h
      rw [show A 0 ω = 0 from congrFun hA0 ω] at h
      exact h
    simp [g, ENNReal.toReal_ofReal hAnNonneg]
  refine ⟨A, M, ?_, hRealConverges, hAinfRealInt, ?_⟩
  · intro n ω
    exact hDecomp n ω
  · convert hAinfRealBound using 1

end ProSto.Martingales
