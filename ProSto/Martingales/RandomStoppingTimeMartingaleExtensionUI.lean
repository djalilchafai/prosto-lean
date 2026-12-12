import ProSto.Martingales.RandomStoppingTimeMartingaleExtensionBounded
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Random-time martingale identity: uniformly integrable case

Source: `ch-martingales.tex:1319–1330`. For `A ∈ ℱ_S`, the proof uses
`A_N = A ∩ {S ≤ N}`, applies the bounded case to `S ∧ N` and `T ∧ N`, and
passes to the limit using uniform integrability of the two stopped processes.
-/

open MeasureTheory
open Filter Topology

set_option maxHeartbeats 1500000

namespace ProSto.Martingales

/-- Multiplication by a varying event preserves uniform integrability. This is
the UI step needed for the source's moving events `A_N`. -/
private theorem uniformIntegrable_indicator_family
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n))
    (hUI : UniformIntegrable f 1 μ) :
    UniformIntegrable (fun n => (A n).indicator (f n)) 1 μ := by
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := (unifIntegrable_iff.mp hUI.1) ε hε
    refine ⟨δ, hδ, fun n s hs => ?_⟩
    calc
      eLpNorm ((A n).indicator (f n)) 1 (μ.restrict s) ≤
          eLpNorm (f n) 1 (μ.restrict s) :=
      eLpNorm_indicator_le (f := f n) (μ := μ.restrict s) (hA n).nullMeasurableSet
      _ ≤ ε := hsmall n s hs
  · exact lt_of_le_of_lt (iSup_mono fun n =>
      eLpNorm_indicator_le (f := f n) (μ := μ) (hA n).nullMeasurableSet) hUI.2

private def stoppingEventApprox
    {Ω : Type*} (S : Ω → ℕ) (A : Set Ω) (n : ℕ) : Set Ω :=
  A ∩ {ω | S ω ≤ n}

private noncomputable def stoppedAtOnEvent
    {Ω : Type*} (M : ℕ → Ω → ℝ) (R S : Ω → ℕ) (A : Set Ω) : ℕ → Ω → ℝ :=
  fun n => (stoppingEventApprox S A n).indicator (fun ω => stoppedAt M R n ω)

private theorem stoppedAtOnEvent_uniformIntegrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (R S : Ω → ℕ) (A : Set Ω)
    (hA : MeasurableSet A)
    (hS : ∀ n, MeasurableSet {ω | S ω ≤ n})
    (hUI : UniformIntegrable (fun n ω => stoppedAt M R n ω) 1 μ) :
    UniformIntegrable (stoppedAtOnEvent M R S A) 1 μ := by
  apply uniformIntegrable_indicator_family
    (fun n ω => stoppedAt M R n ω) (stoppingEventApprox S A) ?_ hUI
  intro n
  exact hA.inter (hS n)

/-- Uniform integrability gives the source's L¹ convergence after multiplying
by the increasing events `A ∩ {S ≤ n}`. -/
private theorem stoppedAtOnEvent_integral_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (R S : Ω → ℕ) (A : Set Ω)
    (hA : MeasurableSet[mΩ] A)
    (hS : ∀ n, MeasurableSet[mΩ] {ω | S ω ≤ n})
    (hUI : UniformIntegrable (fun n ω => stoppedAt M R n ω) 1 μ) :
    Tendsto (fun n => ∫ ω, stoppedAtOnEvent M R S A n ω ∂μ) atTop
      (𝓝 (∫ ω in A, M (R ω) ω ∂μ)) := by
  have hStoppedLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => stoppedAt M R n ω) atTop (𝓝 (M (R ω) ω)) := by
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_atTop.2 ⟨R ω, fun n hn => hn⟩] with n hn
    simp [stoppedAt, Nat.min_eq_right hn]
  have hTerminalInt : Integrable (fun ω => M (R ω) ω) μ :=
    hUI.integrable_of_ae_tendsto hStoppedLimit
  let gLimit : Ω → ℝ := A.indicator (fun ω => M (R ω) ω)
  have hApproxMeas (n : ℕ) : MeasurableSet[mΩ] (stoppingEventApprox S A n) :=
    hA.inter (hS n)
  have hApproxUI : UniformIntegrable (stoppedAtOnEvent M R S A) 1 μ :=
    stoppedAtOnEvent_uniformIntegrable M R S A hA hS hUI
  have hApproxInt (n : ℕ) : Integrable (stoppedAtOnEvent M R S A n) μ := by
    rw [stoppedAtOnEvent, integrable_indicator_iff (hApproxMeas n)]
    exact (memLp_one_iff_integrable.mp (hUI.memLp n)).integrableOn
  have hLimitLp : MemLp gLimit 1 μ := memLp_one_iff_integrable.mpr
    (hTerminalInt.indicator hA)
  have hAE : ∀ᵐ ω ∂μ,
      Tendsto (fun n => stoppedAtOnEvent M R S A n ω) atTop (𝓝 (gLimit ω)) := by
    filter_upwards with ω
    by_cases hωA : ω ∈ A
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_atTop.2 ⟨max (R ω) (S ω), fun n hn => hn⟩] with n hn
      have hnR : R ω ≤ n := le_trans (le_max_left _ _) hn
      have hnS : S ω ≤ n := le_trans (le_max_right _ _) hn
      have hmem : ω ∈ stoppingEventApprox S A n := ⟨hωA, hnS⟩
      simp only [gLimit, stoppedAtOnEvent, stoppingEventApprox]
      rw [Set.indicator_of_mem (show ω ∈ A from hωA),
        Set.indicator_of_mem (show ω ∈ A ∩ {ω | S ω ≤ n} from ⟨hωA, hnS⟩)]
      simp [stoppedAt, Nat.min_eq_right hnR]
    · simp [stoppedAtOnEvent, stoppingEventApprox, gLimit, hωA]
  have hL1 : Tendsto
      (fun n => eLpNorm (stoppedAtOnEvent M R S A n - gLimit) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => hApproxUI.aestronglyMeasurable n) hLimitLp
      hApproxUI.unifIntegrable hAE
  have hIntegrals := tendsto_integral_of_L1' gLimit
    (Filter.Eventually.of_forall hApproxInt) hL1
  simpa [gLimit, stoppedAtOnEvent, stoppingEventApprox,
    integral_indicator hA] using hIntegrals

/-- The fixed-truncation identity, following the bounded case of the source. -/
private theorem randomStopping_bounded_truncation_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (S T : Ω → ℕ)
    (hS : ∀ n, MeasurableSet[ℱ n] {ω | S ω ≤ n})
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (A : Set Ω)
    (hA : MeasurableSet[(show IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) from by
      intro n
      simpa using hS n).measurableSpace] A)
    (N : ℕ) :
    ∫ ω in stoppingEventApprox S A N, M (min (S ω) N) ω ∂μ =
      ∫ ω in stoppingEventApprox S A N, M (min (T ω) N) ω ∂μ := by
  let hSstop : IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) := by
    intro n
    simpa using hS n
  let hTstop : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)) := by
    intro n
    simpa using hT n
  let Aset := stoppingEventApprox S A
  let Sapprox : Ω → ℕ := fun ω => min (S ω) N
  let Tapprox : Ω → ℕ := fun ω => min (T ω) N
  have hAambient : MeasurableSet[mΩ] A := hSstop.measurableSpace_le A hA
  have hAsetMeas : MeasurableSet[mΩ] (Aset N) :=
    hAambient.inter ((ℱ.le N) _ (hS N))
  have hSapproxStop : IsStoppingTime ℱ
      (fun ω => (Sapprox ω : WithTop ℕ)) := by
    convert hSstop.min_const N using 1
  have hTapproxStop : IsStoppingTime ℱ
      (fun ω => (Tapprox ω : WithTop ℕ)) := by
    convert hTstop.min_const N using 1
  have hSapproxMeas (k : ℕ) : MeasurableSet[ℱ k] {ω | Sapprox ω ≤ k} := by
    simpa using hSapproxStop k
  have hTapproxMeas (k : ℕ) : MeasurableSet[ℱ k] {ω | Tapprox ω ≤ k} := by
    simpa using hTapproxStop k
  have hAapproxMeas : MeasurableSet[hSapproxStop.measurableSpace] (Aset N) := by
    change MeasurableSet[(hSstop.min_const N).measurableSpace] (Aset N)
    apply (hSstop.measurableSet_min_const_iff (Aset N) (i := N)).2
    constructor
    · simpa [Aset, stoppingEventApprox] using hA.inter (hSstop.measurableSet_le' N)
    · simpa [Aset, stoppingEventApprox] using hA.2 N
  have hSTapprox : ∀ᵐ ω ∂μ, Sapprox ω ≤ Tapprox ω := by
    filter_upwards [hST] with ω hω
    exact min_le_min hω le_rfl
  have hTBound : ∀ᵐ ω ∂μ, Tapprox ω ≤ N := by
    filter_upwards with ω
    exact Nat.min_le_right _ _
  have hCE := randomStopping_condExp_bounded μ ℱ M hM
    Sapprox Tapprox hSapproxMeas hTapproxMeas hSTapprox N hTBound
  have hTapproxInt : Integrable (fun ω => M (Tapprox ω) ω) μ :=
    (bounded_stopping_integral_eq μ ℱ M hM Tapprox hTapproxMeas N hTBound).1
  calc
    ∫ ω in Aset N, M (Sapprox ω) ω ∂μ =
        ∫ ω in Aset N, μ[(fun ω => M (Tapprox ω) ω) |
          hSapproxStop.measurableSpace] ω ∂μ := by
      apply setIntegral_congr_ae hAsetMeas
      filter_upwards [hCE.symm] with ω hω hmem
      exact hω
    _ = ∫ ω in Aset N, M (Tapprox ω) ω ∂μ :=
      setIntegral_condExp hSapproxStop.measurableSpace_le
        hTapproxInt hAapproxMeas

/-- The set-integral identity from the source's UI truncation argument. -/
theorem setIntegral_randomStopping_ui
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (S T : Ω → ℕ)
    (hS : ∀ n, MeasurableSet[ℱ n] {ω | S ω ≤ n})
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSUI : UniformIntegrable (fun n ω => stoppedAt M S n ω) 1 μ)
    (hTUI : UniformIntegrable (fun n ω => stoppedAt M T n ω) 1 μ)
    (A : Set Ω)
    (hA : MeasurableSet[(show IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) from by
      intro n
      simpa using hS n).measurableSpace] A) :
    ∫ ω in A, M (S ω) ω ∂μ = ∫ ω in A, M (T ω) ω ∂μ := by
  let hSstop : IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) := by
    intro n
    simpa using hS n
  have hAambient : MeasurableSet[mΩ] A := hSstop.measurableSpace_le A hA
  have hAmbientS (n : ℕ) : MeasurableSet[mΩ] {ω | S ω ≤ n} :=
    (ℱ.le n) _ (hS n)
  have hSIntegralLimit := stoppedAtOnEvent_integral_tendsto
    μ M S S A hAambient hAmbientS hSUI
  have hTIntegralLimit := stoppedAtOnEvent_integral_tendsto
    μ M T S A hAambient hAmbientS hTUI
  have hBoundedIntegral (N : ℕ) := randomStopping_bounded_truncation_integral
    μ ℱ M hM S T hS hT hST A hA N
  have hEqualIntegrals (N : ℕ) :
      (∫ ω, stoppedAtOnEvent M S S A N ω ∂μ) =
        ∫ ω, stoppedAtOnEvent M T S A N ω ∂μ := by
    have h := hBoundedIntegral N
    change ∫ ω, (stoppingEventApprox S A N).indicator
      (fun ω => M (min N (S ω)) ω) ω ∂μ =
      ∫ ω, (stoppingEventApprox S A N).indicator
      (fun ω => M (min N (T ω)) ω) ω ∂μ
    rw [show stoppingEventApprox S A N = A ∩ {ω | S ω ≤ N} from rfl]
    rw [integral_indicator (hAambient.inter (hAmbientS N)),
      integral_indicator (hAambient.inter (hAmbientS N))]
    simpa [stoppingEventApprox, Nat.min_comm] using h
  exact tendsto_nhds_unique
    (hSIntegralLimit.congr' (Filter.Eventually.of_forall hEqualIntegrals))
    hTIntegralLimit

/-- Conditional-expectation form of the source result. This theorem currently
uses natural-valued stopping times, so they are finite everywhere. -/
theorem randomStopping_condExp_ui
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (S T : Ω → ℕ)
    (hS : ∀ n, MeasurableSet[ℱ n] {ω | S ω ≤ n})
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSUI : UniformIntegrable (fun n ω => stoppedAt M S n ω) 1 μ)
    (hTUI : UniformIntegrable (fun n ω => stoppedAt M T n ω) 1 μ) :
    μ[fun ω => M (T ω) ω |
      (show IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) from by
        intro n
        simpa using hS n).measurableSpace] =ᵐ[μ]
      fun ω => M (S ω) ω := by
  let hSstop : IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) := by
    intro n
    simpa using hS n
  let σS := hSstop.measurableSpace
  have hStoppedTLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => stoppedAt M T n ω) atTop (𝓝 (M (T ω) ω)) := by
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_atTop.2 ⟨T ω, fun n hn => hn⟩] with n hn
    simp [stoppedAt, Nat.min_eq_right hn]
  have hTInt : Integrable (fun ω => M (T ω) ω) μ :=
    hTUI.integrable_of_ae_tendsto hStoppedTLimit
  have hStoppedSLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => stoppedAt M S n ω) atTop (𝓝 (M (S ω) ω)) := by
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_atTop.2 ⟨S ω, fun n hn => hn⟩] with n hn
    simp [stoppedAt, Nat.min_eq_right hn]
  have hSInt : Integrable (fun ω => M (S ω) ω) μ :=
    hSUI.integrable_of_ae_tendsto hStoppedSLimit
  have hSprogressive : IsStronglyProgressive ℱ M :=
    hM.stronglyAdapted.isStronglyProgressive_of_discrete
  have hSmeas : Measurable[σS] (fun ω => M (S ω) ω) := by
    change Measurable[σS] (stoppedValue M (fun ω => (S ω : WithTop ℕ)))
    exact measurable_stoppedValue hSprogressive hSstop
  have hSetIntegral : ∀ A : Set Ω, MeasurableSet[σS] A →
      ∫ ω in A, M (S ω) ω ∂μ = ∫ ω in A, M (T ω) ω ∂μ := by
    intro A hA
    exact setIntegral_randomStopping_ui μ ℱ M hM S T hS hT hST
      hSUI hTUI A hA
  have hCE := ae_eq_condExp_of_forall_setIntegral_eq hSstop.measurableSpace_le
    hTInt (fun A hA hAfin => hSInt.integrableOn)
    (fun A hA hAfin => hSetIntegral A hA)
    hSmeas.aestronglyMeasurable
  exact hCE.symm

end ProSto.Martingales
