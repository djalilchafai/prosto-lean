import ProSto.Martingales.DoobSubmartingalePositivePartDecompositionBound
import ProSto.Martingales.DoobSubmartingaleCompensatorMCT
import ProSto.Martingales.DoobSubmartingaleCompensator
import ProSto.Martingales.DoobPositiveExponentialTransform

/-! Krickeberg's source decomposition and convergence for `doobsousmartborL1`,
ch-martingales.tex:1828–1910. -/

open Filter MeasureTheory
open scoped Topology ProbabilityTheory ENNReal

namespace ProSto.Martingales

theorem canonical_positivePart_compensator_expectation_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hAbsBounded : BddAbove
      (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ)) :
    ∀ n, ∫ ω, doobExistencePredictablePart ℱ μ
      (fun k ω => max (X k ω) 0) n ω ∂μ ≤
      sSup (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ) := by
  classical
  let Xplus : ℕ → Ω → ℝ := fun n ω => max (X n ω) 0
  have hXplusInt (n : ℕ) : Integrable (Xplus n) μ :=
    (hX.integrable n).pos_part
  have hXplusSub : Submartingale Xplus ℱ μ := by
    apply positivePart_of_submartingale_is_submartingale μ ℱ X hX
    exact hXplusInt
  rcases hXplusSub with ⟨hXplusAdapted, _, hXplusIntegrable⟩
  have hXplusStrong (n : ℕ) : StronglyMeasurable[ℱ n] (Xplus n) :=
    hXplusAdapted n
  obtain ⟨hA0, hM0, hAIntegrable, hAAdapted, hMIntegrable, hMAdapted,
      _hAPredictable, hMMartingale, hDecomposition⟩ :=
    doobDecomposition_exists_from_conditional_increments
      ℱ Xplus hXplusIntegrable hXplusStrong
  let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Xplus
  let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Xplus
  have hMExpectation (n : ℕ) : ∫ ω, M n ω ∂μ = 0 := by
    have hConditional := hMMartingale.condExp_ae_eq (show 0 ≤ n by omega)
    calc
      ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le 0)
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae hConditional
      _ = 0 := by
        have hMZero : M 0 = fun _ : Ω => (0 : ℝ) := hM0
        rw [integral_congr_ae (Filter.Eventually.of_forall
          fun ω => congrFun hMZero ω)]
        simp
  have hAExpectationIdentity (n : ℕ) :
      ∫ ω, A n ω ∂μ =
        ∫ ω, Xplus n ω ∂μ - ∫ ω, Xplus 0 ω ∂μ := by
    have hPointwise : A n = fun ω => Xplus n ω - Xplus 0 ω - M n ω := by
      funext ω
      have h := hDecomposition n ω
      dsimp [A, M] at *
      dsimp [Xplus] at h
      linarith
    calc
      ∫ ω, A n ω ∂μ = ∫ ω, Xplus n ω - Xplus 0 ω - M n ω ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω =>
          congrFun hPointwise ω)
      _ = (∫ ω, Xplus n ω - Xplus 0 ω ∂μ) - ∫ ω, M n ω ∂μ :=
        integral_sub ((hXplusIntegrable n).sub (hXplusIntegrable 0))
          (hMIntegrable n)
      _ = ∫ ω, Xplus n ω ∂μ - ∫ ω, Xplus 0 ω ∂μ := by
        rw [integral_sub (hXplusIntegrable n) (hXplusIntegrable 0),
          hMExpectation n]
        ring
  have hPositiveLeAbs (n : ℕ) :
      ∫ ω, Xplus n ω ∂μ ≤ ∫ ω, |X n ω| ∂μ := by
    change ∫ ω, max (X n ω) 0 ∂μ ≤ ∫ ω, |X n ω| ∂μ
    apply integral_mono_ae (hXplusIntegrable n) (hX.integrable n).abs
    filter_upwards with ω
    by_cases h : 0 ≤ X n ω
    · change max (X n ω) 0 ≤ |X n ω|
      rw [max_eq_left h, abs_of_nonneg h]
    · have hlt : X n ω < 0 := lt_of_not_ge h
      change max (X n ω) 0 ≤ |X n ω|
      rw [max_eq_right (le_of_lt hlt), abs_of_neg hlt]
      exact neg_nonneg.mpr (le_of_lt hlt)
  have hPositiveLeSup (n : ℕ) :
      ∫ ω, Xplus n ω ∂μ ≤
        sSup (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ) :=
    le_trans (hPositiveLeAbs n)
      (le_csSup hAbsBounded (Set.mem_range_self n))
  have hInitialNonneg : 0 ≤ ∫ ω, Xplus 0 ω ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω => le_max_right _ _)
  intro n
  change ∫ ω, A n ω ∂μ ≤ _
  rw [hAExpectationIdentity n]
  linarith [hPositiveLeSup n, hInitialNonneg]

/-- Krickeberg decomposition: the source L¹ bound constructs two positive
supermartingales and hence an integrable almost-sure limit for X. -/
theorem submartingale_L1_bounded_source_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hBound : BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      (Tendsto (fun n => eLpNorm (X n - L) 1 μ) atTop (𝓝 0) ↔
        UniformIntegrable X 1 μ) := by
  classical
  let P : ℕ → Ω → ℝ := fun n ω => max (X n ω) 0
  have hPint (n : ℕ) : Integrable (P n) μ := (hX.integrable n).pos_part
  have hPsub : Submartingale P ℱ μ :=
    positivePart_of_submartingale_is_submartingale μ ℱ X hX hPint
  let A := doobExistencePredictablePart ℱ μ P
  let M := doobExistenceMartingalePart ℱ μ P
  obtain ⟨hA0, _, hAint, hAadapt, _, _, _, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ P hPint hPsub.stronglyAdapted
  have hAmono : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) := by
    filter_upwards [doobPredictableCandidate_increasing_and_nonneg_ae ℱ P hPsub] with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω.1
  let C := sSup (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)
  have hC : 0 ≤ C := le_trans (integral_nonneg fun ω => abs_nonneg (X 0 ω))
    (le_csSup hBound (Set.mem_range_self 0))
  obtain ⟨hAfin, hAlim, hAinfInt, _⟩ := doobCompensator_mct_integrable_limit A C hC
    (fun ω => congrFun hA0 ω) (fun n => ((hAadapt n).mono (ℱ.le n)).measurable)
    hAint hAmono (canonical_positivePart_compensator_expectation_bound ℱ X hX hBound)
  let Ainf : Ω → ℝ := fun ω => (doobPositiveAInfinity A ω).toReal
  have hAle (n : ℕ) : A n ≤ᵐ[μ] Ainf := by
    filter_upwards [hAlim, hAmono] with ω hlim hmono
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨n, fun k hk => hmono hk⟩)
  have hAleCE (n : ℕ) : A n ≤ᵐ[μ] μ[Ainf | ℱ n] := by
    have hm := condExp_mono (m := ℱ n) (hAint n) hAinfInt (hAle n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hAadapt n) (hAint n)] at hm
    exact hm
  let Y : ℕ → Ω → ℝ := fun n ω => P 0 ω + M n ω + μ[Ainf | ℱ n] ω
  have hYmart : Martingale Y ℱ μ :=
    ((martingale_const_fun ℱ μ (hPsub.stronglyAdapted 0) (hPint 0)).add hMmart).add
      (martingale_condExp Ainf ℱ μ)
  have hPY (n : ℕ) : P n ≤ᵐ[μ] Y n := by
    filter_upwards [hAleCE n] with ω hω
    have hd := hDecomp n ω
    change P n ω ≤ P 0 ω + M n ω + μ[Ainf | ℱ n] ω
    linarith
  have hYpos (n : ℕ) : 0 ≤ᵐ[μ] Y n := by
    filter_upwards [hPY n] with ω hω
    exact le_trans (le_max_right (X n ω) 0) hω
  let Z : ℕ → Ω → ℝ := Y - X
  have hZsuper : Supermartingale Z ℱ μ := hYmart.supermartingale.sub_submartingale hX
  have hZpos (n : ℕ) : 0 ≤ᵐ[μ] Z n := by
    filter_upwards [hPY n] with ω hω
    change 0 ≤ Y n ω - X n ω
    exact sub_nonneg.mpr (le_trans (le_max_left _ _) hω)
  obtain ⟨Ylim, _, hYint, hYconv, _⟩ :=
    positiveSupermartingale_source_convergence ℱ Y hYmart.supermartingale hYpos
  obtain ⟨Zlim, _, hZint, hZconv, _⟩ :=
    positiveSupermartingale_source_convergence ℱ Z hZsuper hZpos
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Ylim ω - Zlim ω)) := by
    filter_upwards [hYconv, hZconv] with ω hy hz
    have ht := hy.sub hz
    have heq : (fun n => Y n ω - Z n ω) = (fun n => X n ω) := by
      funext n
      change Y n ω - (Y n ω - X n ω) = X n ω
      ring
    rw [heq] at ht
    exact ht
  refine ⟨Ylim - Zlim, hYint.sub hZint, hconv, ?_⟩
  exact tendsto_L1_iff_uniformIntegrable_of_ae_tendsto X (Ylim - Zlim)
    (fun n => (memLp_one_iff_integrable.mpr (hX.integrable n))) (memLp_one_iff_integrable.mpr (hYint.sub hZint)) hconv

/-- The third source clause: bounded positive-part expectations suffice
for bounded L¹ norms of a submartingale. -/
theorem submartingale_abs_integrals_bddAbove_iff_positivePart
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) :
    BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ) ↔
      BddAbove (Set.range fun n : ℕ => ∫ ω, max (X n ω) 0 ∂μ) := by
  constructor
  · exact submartingale_positivePart_integrals_bddAbove ℱ X hX
  · intro hBound
    let S := sSup (Set.range fun n : ℕ => ∫ ω, max (X n ω) 0 ∂μ)
    refine ⟨2 * S - ∫ ω, X 0 ω ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hp : ∫ ω, max (X n ω) 0 ∂μ ≤ S :=
      le_csSup hBound (Set.mem_range_self n)
    have hn := submartingale_negativePart_integral_le_sSup ℱ X hX hBound n
    have hid : (∫ ω, |X n ω| ∂μ) =
        (∫ ω, max (X n ω) 0 ∂μ) + ∫ ω, max (-X n ω) 0 ∂μ := by
      rw [← integral_add (hX.integrable n).pos_part (hX.integrable n).neg_part]
      apply integral_congr_ae
      filter_upwards with ω
      by_cases h : 0 ≤ X n ω
      · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · have hh := le_of_not_ge h
        simp [abs_of_nonpos hh, max_eq_right hh, max_eq_left (neg_nonneg.mpr hh)]
    dsimp [S] at *
    linarith

end ProSto.Martingales
