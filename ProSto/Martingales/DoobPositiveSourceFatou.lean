import ProSto.Martingales.DoobPositiveSourceStoppedEnergy
import ProSto.Martingales.DoobPositiveSupermartingaleThresholdDiverges
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The untruncated second-moment bound for the source martingale part

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1777–1790.
For each fixed n, the stopped martingale agrees eventually with M_n as the
integer threshold tends to infinity. Fatou and the finite-threshold energy
bound then give `E[M_n²]≤1`. All path-range and monotonicity inputs remain
almost-sure statements; this is a source-facing wrapper, not a pointwise
strengthening of those hypotheses.
-/

open Filter MeasureTheory
open scoped ENNReal Topology ProbabilityTheory NNReal

namespace ProSto.Martingales

/-- The source's `R→∞` and Fatou step after the fixed-threshold stopped energy
estimate. The Doob decomposition is constructed from `Y=f(X)` and the a.e.
range/monotonicity contracts are retained as such.
-/
theorem doobPositiveSource_secondMoment_and_memLp_two
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f))
    (n : ℕ) :
    let Y : ℕ → Ω → ℝ := fun k ω => doobPositiveTransformReal f (X k ω)
    let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
    MemLp (M n) 2 μ ∧ ∫ ω, (M n ω) ^ 2 ∂μ ≤ 1 := by
  classical
  dsimp
  let Y : ℕ → Ω → ℝ := fun k ω => doobPositiveTransformReal f (X k ω)
  have hTransform := doobPositiveTransform_of_positive_supermartingale
    ℱ X hX hXpositive f hStrict hConvex
  have hYsub : Submartingale Y ℱ μ := hTransform.1
  have hYrange : ∀ k, 0 ≤ᵐ[μ] Y k ∧ Y k ≤ᵐ[μ] 1 := hTransform.2
  rcases hYsub with ⟨hYadapted, _, hYintegrable⟩
  have hYstrong : ∀ k, StronglyMeasurable[ℱ k] (Y k) := hYadapted
  obtain ⟨hA0, _, _, _, _, _, hApred, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ Y hYintegrable hYstrong
  let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Y
  let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
  have hAmonoAE : ∀ᵐ ω ∂μ, Monotone (fun k => A k ω) := by
    filter_upwards
      [doobPredictableCandidate_increasing_and_nonneg_ae ℱ Y hTransform.1]
      with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω.1
  have hA0' : ∀ ω, A 0 ω = 0 := fun ω => congrFun hA0 ω
  have hApred' : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)) := by
    intro k
    simpa [A, doobExistencePredictablePart] using hApred k
  let stopped (r : ℕ) : ℕ → Ω → ℝ := fun j ω =>
    doobPositiveMartingaleStoppedAt M
      (doobPositiveDriftTruncationTime A (r : ℝ)) j ω
  have hStoppedMartingale (r : ℕ) : Martingale (stopped r) ℱ μ := by
    dsimp [stopped]
    exact doobPositiveDriftStoppedMartingale ℱ M A hMmart (r : ℝ) hApred'
  have hStoppedAdapted (r : ℕ) : StronglyAdapted ℱ (stopped r) :=
    (hStoppedMartingale r).stronglyAdapted
  have hYrangeAll : ∀ᵐ ω ∂μ, ∀ k, (0 : ℝ) ≤ Y k ω ∧ Y k ω ≤ (1 : ℝ) :=
    ae_all_iff.mpr fun k => by
      filter_upwards [(hYrange k).1, (hYrange k).2] with ω hlo hhi
      change (0 : ℝ) ≤ Y k ω at hlo
      change Y k ω ≤ (1 : ℝ) at hhi
      exact ⟨hlo, hhi⟩
  have hStoppedBound (r : ℕ) : ∀ᵐ ω ∂μ, ‖stopped r n ω‖ ≤ 1 + (r : ℝ) := by
    filter_upwards [hAmonoAE, hYrangeAll] with ω hmono hYω
    let j := min n (WithTop.untopD n
      (doobPositiveDriftTruncationTime A (r : ℝ) ω))
    have hAstopNonneg : 0 ≤ A j ω := by
      have h := hmono (show 0 ≤ j by omega)
      change A 0 ω ≤ A j ω at h
      rw [hA0' ω] at h
      exact h
    have hAstopBound : A j ω ≤ (r : ℝ) := by
      change doobPositiveDriftStoppedAt A
        (doobPositiveDriftTruncationTime A (r : ℝ)) n ω ≤ (r : ℝ)
      exact doobPositiveDriftStoppedAt_le A (r : ℝ)
        (by exact_mod_cast (Nat.zero_le r)) hA0' n ω
    have hDecompAt := hDecomp j ω
    have hMstopEq : stopped r n ω = Y j ω - Y 0 ω - A j ω := by
      dsimp [stopped, doobPositiveMartingaleStoppedAt]
      change M j ω = Y j ω - Y 0 ω - A j ω
      linarith
    rw [Real.norm_eq_abs, hMstopEq]
    apply (abs_le).2
    constructor <;> nlinarith [hAstopNonneg, hAstopBound,
      (hYω j).1, (hYω j).2, (hYω 0).1, (hYω 0).2]
  have hStoppedL2 (r : ℕ) : MemLp (stopped r n) 2 μ :=
    MemLp.of_bound (μ := μ) (p := 2)
      ((hStoppedAdapted r n).mono (ℱ.le n)).aestronglyMeasurable
      (1 + (r : ℝ)) (hStoppedBound r)
  let g (r : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((stopped r n ω) ^ 2)
  have hIntegralBound (r : ℕ) : ∫⁻ ω, g r ω ∂μ ≤ 1 := by
    have hEnergy := doobPositiveSource_stoppedEnergy ℱ X hX hXpositive f
      hStrict hConvex (r : ℝ) n (by exact_mod_cast (Nat.zero_le r))
    have hSqNonneg : 0 ≤ᵐ[μ] fun ω => (stopped r n ω) ^ 2 := by
      filter_upwards with ω
      exact sq_nonneg _
    calc
      ∫⁻ ω, g r ω ∂μ = ENNReal.ofReal (∫ ω, (stopped r n ω) ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal
          (hStoppedL2 r).integrable_sq hSqNonneg).symm
      _ ≤ 1 := by simpa [g] using ENNReal.ofReal_le_ofReal hEnergy
  have hPointwiseEventually (ω : Ω) :
      ∀ᶠ r : ℕ in atTop, g r ω = ENNReal.ofReal ((M n ω) ^ 2) := by
    filter_upwards
      [doobPositiveMartingaleStoppedAt_natThreshold_eventually_eq M A n ω]
      with r hr
    simp [g, stopped, hr]
  have hLiminfPointwise (ω : Ω) :
      Filter.liminf (fun r => g r ω) atTop = ENNReal.ofReal ((M n ω) ^ 2) := by
    have hTendsto : Tendsto (fun r => g r ω) atTop
        (𝓝 (ENNReal.ofReal ((M n ω) ^ 2))) :=
      tendsto_nhds_of_eventually_eq (hPointwiseEventually ω)
    exact hTendsto.liminf_eq
  have hMeasurable (r : ℕ) : Measurable (g r) := by
    have hStopMeas : Measurable (stopped r n) :=
      ((hStoppedAdapted r n).mono (ℱ.le n)).measurable
    have hSqMeas : Measurable (fun ω => (stopped r n ω) ^ 2) := by
      convert hStopMeas.mul hStopMeas using 1
      ext ω
      simp [pow_two]
    exact ENNReal.measurable_ofReal.comp hSqMeas
  have hFatou := MeasureTheory.lintegral_liminf_le (μ := μ) (u := atTop) hMeasurable
  have hLiminfIntegralLe :
      Filter.liminf (fun r => ∫⁻ ω, g r ω ∂μ) atTop ≤ 1 :=
    Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall hIntegralBound)
  have hFatouBound : ∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ ≤ 1 := by
    have hEq :
        (∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ) =
          ∫⁻ ω, Filter.liminf (fun r => g r ω) atTop ∂μ := by
      congr 1
      funext ω
      exact (hLiminfPointwise ω).symm
    calc
      ∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ =
          ∫⁻ ω, Filter.liminf (fun r => g r ω) atTop ∂μ := hEq
      _ ≤ Filter.liminf (fun r => ∫⁻ ω, g r ω ∂μ) atTop := hFatou
      _ ≤ 1 := hLiminfIntegralLe
  have hMMeas : AEStronglyMeasurable (M n) μ :=
    ((hMmart.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable
  have hSqMeas : AEStronglyMeasurable (fun ω => (M n ω) ^ 2) μ := by
    convert hMMeas.mul hMMeas using 1
    ext ω
    simp [pow_two]
  have hSqNonneg : 0 ≤ᵐ[μ] fun ω => (M n ω) ^ 2 := by
    filter_upwards with ω
    exact sq_nonneg _
  have hSqIntegrable : Integrable (fun ω => (M n ω) ^ 2) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hSqMeas hSqNonneg).1
    exact ne_of_lt (lt_of_le_of_lt hFatouBound (by norm_num))
  have hRealEq :
      ENNReal.ofReal (∫ ω, (M n ω) ^ 2 ∂μ) =
        ∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hSqIntegrable hSqNonneg
  have hBound := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
    (le_trans (le_of_eq hRealEq) hFatouBound)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hSqNonneg),
    ENNReal.toReal_one] at hBound
  refine ⟨(memLp_two_iff_integrable_sq hMMeas).2 hSqIntegrable, ?_⟩
  simpa [M] using hBound

/-- Projection of the source Fatou estimate for callers that only need the
second-moment bound. The companion theorem also exposes the square-integrable
conclusion derived from the same ENNReal Fatou argument. -/
theorem doobPositiveSource_secondMoment_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f))
    (n : ℕ) :
    let Y : ℕ → Ω → ℝ := fun k ω => doobPositiveTransformReal f (X k ω)
    let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
    ∫ ω, (M n ω) ^ 2 ∂μ ≤ 1 := by
  exact (doobPositiveSource_secondMoment_and_memLp_two
    ℱ X hX hXpositive f hStrict hConvex n).2

end ProSto.Martingales
