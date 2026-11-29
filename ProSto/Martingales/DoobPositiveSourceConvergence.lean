import ProSto.Martingales.DoobPositiveSourceFatou
import ProSto.Martingales.DoobPositiveSupermartingaleConditionalFatou
import ProSto.Martingales.DoobAlmostSureL1UniformIntegrability
import ProSto.Martingales.L2MartingaleAlmostSureLimit

/-!
# Source-facing convergence assembly for `doobsurmartpos`

Source: `ch-martingales.tex:1780–1824`. This module consumes the Fatou bound
for the canonical Doob martingale part, applies the course's `martborL2`
convergence result, combines it with monotone convergence of the canonical
predictable part, and follows the source transform back to X. It includes the
ordinary and conditional Fatou conclusions and the final UI/L¹ equivalence.
-/

open Filter MeasureTheory
open scoped ENNReal Topology NNReal ProbabilityTheory

namespace ProSto.Martingales

/-- The source convergence argument for a positive supermartingale. The
returned extended limit is the source convention `f⁻¹(0)=∞`; positivity of X
is kept in the course's almost-sure, coordinatewise form. -/
theorem doobPositiveSource_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    ∃ Mlim : Lp ℝ 2 μ, ∃ Xlim : Ω → ℝ≥0∞,
      (∀ᵐ ω ∂μ, Tendsto
        (fun n => doobExistenceMartingalePart ℱ μ
          (fun k ω => doobPositiveTransformReal f (X k ω)) n ω)
        atTop (𝓝 ((Mlim : Ω → ℝ) ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 (Xlim ω))) ∧
      Integrable (fun ω => (Xlim ω).toReal) μ ∧
      (∫ ω, (Xlim ω).toReal ∂μ) ≤ ∫ ω, X 0 ω ∂μ ∧
      (∀ᵐ ω ∂μ, Xlim ω < ∞) ∧
      (∀ n, μ[(fun ω => (Xlim ω).toReal) | ℱ n] ≤ᵐ[μ] X n) ∧
      (Tendsto (fun n => eLpNorm (X n - fun ω => (Xlim ω).toReal) 1 μ)
        atTop (𝓝 0) ↔ UniformIntegrable X 1 μ) := by
  classical
  let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
  let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Y
  let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
  have hTransform := doobPositiveTransform_of_positive_supermartingale
    ℱ X hX hXpositive f hStrict hConvex
  have hYsub : Submartingale Y ℱ μ := by simpa [Y] using hTransform.1
  have hYsubForCompensator := hYsub
  have hYrange : ∀ n, 0 ≤ᵐ[μ] Y n ∧ Y n ≤ᵐ[μ] 1 := by
    simpa [Y] using hTransform.2
  rcases hYsub with ⟨hYadapted, _, hYintegrable⟩
  have hYstrong (n : ℕ) : StronglyMeasurable[ℱ n] (Y n) := hYadapted n
  obtain ⟨hA0, hM0, hAint, hAadapted, hMint, _, hApred, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ Y hYintegrable hYstrong
  have hAmonoAE : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) := by
    filter_upwards [doobPredictableCandidate_increasing_and_nonneg_ae ℱ Y
      hYsubForCompensator]
      with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω.1
  have hA0' : ∀ ω, A 0 ω = 0 := fun ω => congrFun hA0 ω
  have hAnonneg (n : ℕ) : 0 ≤ᵐ[μ] A n := by
    filter_upwards [hAmonoAE] with ω hmono
    have h := hmono (show 0 ≤ n by omega)
    change A 0 ω ≤ A n ω at h
    rw [hA0' ω] at h
    exact h
  have hAexpect (n : ℕ) : ∫ ω, A n ω ∂μ ≤ 1 := by
    have hMexpect : ∫ ω, M n ω ∂μ = 0 := by
      have hCE := hMmart.condExp_ae_eq (show 0 ≤ n by omega)
      calc
        ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := by
          symm
          exact integral_condExp (ℱ.le 0)
        _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae hCE
        _ = 0 := by
          rw [integral_congr_ae (Filter.Eventually.of_forall
            fun ω => congrFun hM0 ω)]
          simp
    have hIdentity : ∫ ω, A n ω ∂μ =
        ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
      have hPointwise : A n = fun ω => Y n ω - Y 0 ω - M n ω := by
        funext ω
        have := hDecomp n ω
        linarith
      calc
        ∫ ω, A n ω ∂μ = ∫ ω, Y n ω - Y 0 ω - M n ω ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall
            fun ω => congrFun hPointwise ω)
        _ = (∫ ω, Y n ω - Y 0 ω ∂μ) - ∫ ω, M n ω ∂μ :=
          integral_sub ((hYintegrable n).sub (hYintegrable 0)) (hMint n)
        _ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
          rw [integral_sub (hYintegrable n) (hYintegrable 0), hMexpect]
          ring
    have hYupper : ∫ ω, Y n ω ∂μ ≤ 1 := by
      calc
        ∫ ω, Y n ω ∂μ ≤ ∫ ω, (1 : ℝ) ∂μ :=
          integral_mono_ae (hYintegrable n) (integrable_const 1) (hYrange n).2
        _ = 1 := by simp
    have hY0nonneg : 0 ≤ ∫ ω, Y 0 ω ∂μ := integral_nonneg_of_ae (hYrange 0).1
    rw [hIdentity]
    linarith
  let Ainf : Ω → ℝ≥0∞ := doobPositiveAInfinity A
  have hAmeas (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (A n ω)) :=
    ENNReal.measurable_ofReal.comp ((hAadapted n).mono (ℱ.le n)).measurable
  have hAmonoNN : ∀ᵐ ω ∂μ, Monotone (fun n => ENNReal.ofReal (A n ω)) := by
    filter_upwards [hAmonoAE] with ω hmono
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (hmono hij)
  have hApoint (ω : Ω) (hω : Monotone (fun n => ENNReal.ofReal (A n ω))) :
      Tendsto (fun n => ENNReal.ofReal (A n ω)) atTop (𝓝 (Ainf ω)) := by
    simpa [Ainf, doobPositiveAInfinity] using tendsto_atTop_iSup hω
  have hAlimit : ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (A n ω))
      atTop (𝓝 (Ainf ω)) := by
    filter_upwards [hAmonoNN] with ω hω
    exact hApoint ω hω
  have hACTendsto : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (A n ω) ∂μ)
      atTop (𝓝 (∫⁻ ω, Ainf ω ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hAmeas n).aemeasurable) hAmonoNN hAlimit
  have hAinfBound : ∫⁻ ω, Ainf ω ∂μ ≤ 1 :=
    le_of_tendsto hACTendsto (Filter.Eventually.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hAint n) (hAnonneg n)]
      simpa using ENNReal.ofReal_le_ofReal (hAexpect n))
  have hAinfMeas : Measurable Ainf := by
    dsimp [Ainf, doobPositiveAInfinity]
    exact Measurable.iSup fun n => hAmeas n
  have hAinfFinite : ∀ᵐ ω ∂μ, Ainf ω < ∞ :=
    ae_lt_top hAinfMeas (ne_of_lt (lt_of_le_of_lt hAinfBound (by norm_num)))
  have hAinfRealMeas : Measurable (fun ω => (Ainf ω).toReal) :=
    ENNReal.measurable_toReal.comp hAinfMeas
  have hAinfRealNonneg : 0 ≤ᵐ[μ] fun ω => (Ainf ω).toReal :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hAinfEmbed : (fun ω => ENNReal.ofReal (Ainf ω).toReal) =ᵐ[μ] Ainf := by
    filter_upwards [hAinfFinite] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hAinfInt : Integrable (fun ω => (Ainf ω).toReal) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      hAinfRealMeas.aestronglyMeasurable hAinfRealNonneg).1
    rw [lintegral_congr_ae hAinfEmbed]
    exact ne_of_lt (lt_of_le_of_lt hAinfBound (by norm_num))
  have hApath : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 ((Ainf ω).toReal)) := by
    filter_upwards [hAinfFinite, hAmonoAE] with ω hfinite hmono
    have htoReal := (ENNReal.tendsto_toReal hfinite.ne).comp (hApoint ω (by
      intro i j hij
      exact ENNReal.ofReal_le_ofReal (hmono hij)))
    apply htoReal.congr'
    filter_upwards with n
    have hn : 0 ≤ A n ω := by
      have h := hmono (show 0 ≤ n by omega)
      change A 0 ω ≤ A n ω at h
      rw [hA0' ω] at h
      exact h
    simp [ENNReal.toReal_ofReal hn]
  have hMpair (n : ℕ) : MemLp (M n) 2 μ ∧ ∫ ω, M n ω ^ 2 ∂μ ≤ 1 := by
    simpa [Y, M] using doobPositiveSource_secondMoment_and_memLp_two
      ℱ X hX hXpositive f hStrict hConvex n
  have hL2 : ∀ n, MemLp (M n) 2 μ := fun n => (hMpair n).1
  have hMoment : ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ 1 := fun n => (hMpair n).2
  have hMomentBdd : BddAbove (Set.range fun n => ∫ ω, M n ω ^ 2 ∂μ) :=
    ⟨1, fun z hz => by obtain ⟨n, rfl⟩ := hz; exact hMoment n⟩
  obtain ⟨Mlim, _hMclass, hMpath⟩ :=
    exists_l2_and_ae_limit_of_bddAbove_second_moment ℱ M hMmart hL2 hMomentBdd
  let Ylim : Ω → ℝ := doobPositiveYInfinity Y A Mlim
  have hYpath : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Ylim ω)) := by
    filter_upwards [hApath, hMpath] with ω hAω hMω
    have hSum : Tendsto (fun n => Y 0 ω + M n ω + A n ω) atTop (𝓝 (Ylim ω)) := by
      dsimp [Ylim, doobPositiveYInfinity]
      exact (tendsto_const_nhds.add hMω).add hAω
    exact hSum.congr' (Filter.Eventually.of_forall fun n => (hDecomp n ω).symm)
  have hYlimRange : ∀ᵐ ω ∂μ, Ylim ω ∈ Set.Icc 0 1 := by
    filter_upwards [hYpath, ae_all_iff.mpr fun n => (hYrange n).1,
      ae_all_iff.mpr fun n => (hYrange n).2] with ω hpath hlo hhi
    exact isClosed_Icc.mem_of_tendsto hpath
      (Filter.Eventually.of_forall fun n => ⟨hlo n, hhi n⟩)
  let g : ℝ → ℝ := doobPositiveInverseReal f
  let Xlim : Ω → ℝ≥0∞ := doobPositiveXInfinity Ylim g
  have hYpositive : ∀ n ω, 0 < Y n ω := by
    intro n ω
    exact (doobPositiveTransform_range f (X n ω)).1
  have hYupper : ∀ n ω, Y n ω ≤ 1 := by
    intro n ω
    exact (doobPositiveTransform_range f (X n ω)).2
  have hInv := doobPositiveInverseReal_contracts f
  have hStrictReal := doobPositiveTransformReal_strictAnti f hStrict
  have hInvDiverges := tendsto_inverse_at_zero_of_strictAnti
    (doobPositiveTransformReal f) g hStrictReal
    (fun x hx => (doobPositiveTransform_range f x).1)
    (fun x hx => (doobPositiveTransform_range f x).2) hInv.1 hInv.2.1
  have hInvContinuous : ∀ y, y ∈ Set.Ioc (0 : ℝ) 1 →
      ContinuousWithinAt g (Set.Ioc (0 : ℝ) 1) y := by
    intro y hy
    exact continuousWithinAt_inverse_of_strictAnti (doobPositiveTransformReal f) g
      hStrictReal hInv.1 hInv.2.1 hy
  have hXviaY : ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (g (Y n ω))) atTop
      (𝓝 (Xlim ω)) :=
    doobPositive_inverse_transform_tendsto Y Ylim g hYpositive hYupper
      hYpath hYlimRange hInvContinuous hInvDiverges
  have hXpositiveAll : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ X n ω := ae_all_iff.mpr hXpositive
  have hXpath : ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop
      (𝓝 (Xlim ω)) := by
    filter_upwards [hXpositiveAll, hXviaY] with ω hXω hYω
    have hEq : (fun n => ENNReal.ofReal (X n ω)) =
        fun n => ENNReal.ofReal (g (Y n ω)) := by
      funext n
      have hInvX : g (Y n ω) = X n ω := by
        dsimp [Y, g]
        exact hInv.2.2 (X n ω) (hXω n)
      exact congrArg ENNReal.ofReal hInvX.symm
    simpa [hEq] using hYω
  have hOrdinary := doobPositiveSupermartingale_ordinaryFatou
    ℱ X Xlim hX hXpositive hXpath
  have hXrealPath : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop
      (𝓝 ((Xlim ω).toReal)) := by
    filter_upwards [hXpositiveAll, hXpath, hOrdinary.2.2] with ω hpos hpath hfinite
    have htoReal := (ENNReal.tendsto_toReal hfinite.ne).comp hpath
    apply htoReal.congr'
    filter_upwards with n
    simp [ENNReal.toReal_ofReal (hpos n)]
  have hConditional (n : ℕ) : μ[(fun ω => (Xlim ω).toReal) | ℱ n] ≤ᵐ[μ] X n :=
    supermartingale_condExp_limit_ae_le ℱ X (fun ω => (Xlim ω).toReal)
      hX hXpositive hOrdinary.1
      (Filter.Eventually.of_forall fun ω => ENNReal.toReal_nonneg) hXrealPath n
  have hUI : Tendsto (fun n => eLpNorm (X n - fun ω => (Xlim ω).toReal) 1 μ)
      atTop (𝓝 0) ↔ UniformIntegrable X 1 μ :=
    tendsto_L1_iff_uniformIntegrable_of_ae_tendsto X (fun ω => (Xlim ω).toReal)
      (fun n => memLp_one_iff_integrable.mpr (hX.integrable n))
      (memLp_one_iff_integrable.mpr hOrdinary.1) hXrealPath
  exact ⟨Mlim, Xlim, hMpath, hXpath, hOrdinary.1, hOrdinary.2.1,
    hOrdinary.2.2, hConditional, hUI⟩

end ProSto.Martingales
