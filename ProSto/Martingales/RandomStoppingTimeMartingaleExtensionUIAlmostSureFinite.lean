import ProSto.Martingales.RandomStoppingTimeMartingaleExtensionUI
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Random stopping times finite almost surely: the UI branch

Source: `ch-martingales.tex:1328–1335`. This extension allows stopping times
`S,T : Ω → WithTop ℕ` that are finite almost surely. It uses the common source
truncation `A_N = A ∩ {S ≤ N}`, applies the bounded-time result to `S∧N` and
`T∧N`, and passes to the limit by uniform integrability. On the null event
where a time is `∞`, its terminal natural index is explicitly chosen with
`WithTop.untopD 0`. No completeness of the probability space is assumed.
-/

open MeasureTheory
open Filter Topology

set_option maxHeartbeats 1500000

namespace ProSto.Martingales

/-- The finite natural index representing a possibly infinite time stopped at
`n`; `n` is the chosen value when the time is `∞`. -/
def randomTimeTruncation (R : Ω → WithTop ℕ) (n : ℕ) : Ω → ℕ :=
  fun ω => min n (WithTop.untopD n (R ω))

/-- The selected terminal natural index, with explicit arbitrary extension
zero on the null event where a source time is infinite. -/
def randomTimeFiniteExtension (R : Ω → WithTop ℕ) : Ω → ℕ :=
  fun ω => WithTop.untopD 0 (R ω)

/-- A UI hypothesis for the stopped process, written using the finite natural
representatives `N∧R`; at `R=∞`, the value at each finite horizon is `N`. -/
def randomTimeStoppedUI
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℕ → Ω → ℝ) (R : Ω → WithTop ℕ) : Prop :=
  UniformIntegrable (fun n ω => M (randomTimeTruncation R n ω) ω) 1 μ

private theorem randomTimeTruncation_cast_eq_min
    {Ω : Type*} (R : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    (randomTimeTruncation R n ω : WithTop ℕ) = min (R ω) n := by
  cases hω : R ω with
  | top => simp [randomTimeTruncation, hω]
  | coe t =>
      simp only [randomTimeTruncation, hω, WithTop.untopD_coe]
      exact (WithTop.coe_min n t).trans (min_comm _ _)

private theorem randomTimeTruncation_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (R : Ω → WithTop ℕ)
    (hR : IsStoppingTime ℱ R) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => (randomTimeTruncation R n ω : WithTop ℕ)) := by
  have hEq : (fun ω => (randomTimeTruncation R n ω : WithTop ℕ)) =
      fun ω => min (R ω) n := by
    funext ω
    cases hω : R ω with
    | top => simp [randomTimeTruncation, hω]
    | coe t =>
        simp only [randomTimeTruncation, hω, WithTop.untopD_coe]
        exact (WithTop.coe_min n t).trans (min_comm _ _)
  rw [hEq]
  simpa [min_comm] using hR.min_const n

private def randomTimeEvent
    {Ω : Type*} (R : Ω → WithTop ℕ) (A : Set Ω) (n : ℕ) : Set Ω :=
  A ∩ {ω | R ω ≤ n}

private noncomputable def randomTimeStoppedOnEvent
    {Ω : Type*} (M : ℕ → Ω → ℝ) (R S : Ω → WithTop ℕ)
    (A : Set Ω) : ℕ → Ω → ℝ :=
  fun n => (randomTimeEvent S A n).indicator
    (fun ω => M (randomTimeTruncation R n ω) ω)

private theorem uniformIntegrable_indicator_family_ae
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
  · refine lt_of_le_of_lt (iSup_mono fun n => ?_) hUI.iSup_eLpNorm_lt
    exact eLpNorm_indicator_le (f := f n) (μ := μ) (hA n).nullMeasurableSet

/-- UI plus almost-sure finiteness gives convergence of the stopped process
to the chosen terminal extension and integrability of that extension. -/
theorem randomTimeFiniteExtension_integrable_of_stoppedUI
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (R : Ω → WithTop ℕ)
    (hFinite : ∀ᵐ ω ∂μ, R ω ≠ ⊤)
    (hUI : randomTimeStoppedUI μ M R) :
    Integrable (fun ω => M (randomTimeFiniteExtension R ω) ω) μ := by
  have hLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => M (randomTimeTruncation R n ω) ω) atTop
        (𝓝 (M (randomTimeFiniteExtension R ω) ω)) := by
    filter_upwards [hFinite] with ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_atTop.2 ⟨r, fun n hn => hn⟩] with n hn
    have hterm : randomTimeTruncation R n ω = randomTimeFiniteExtension R ω := by
      simp only [randomTimeTruncation, randomTimeFiniteExtension]
      rw [← hr]
      simp only [WithTop.untopD_coe]
      exact Nat.min_eq_right hn
    rw [hterm]
  exact hUI.integrable_of_ae_tendsto hLimit

private theorem randomTimeStoppedOnEvent_integral_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (R S : Ω → WithTop ℕ) (A : Set Ω)
    (hA : MeasurableSet[mΩ] A) (hS : IsStoppingTime ℱ S)
    (hSFinite : ∀ᵐ ω ∂μ, S ω ≠ ⊤)
    (hRFinite : ∀ᵐ ω ∂μ, R ω ≠ ⊤)
    (hUI : randomTimeStoppedUI μ M R) :
    Tendsto (fun n => ∫ ω, randomTimeStoppedOnEvent M R S A n ω ∂μ)
      atTop (𝓝 (∫ ω in A, M (randomTimeFiniteExtension R ω) ω ∂μ)) := by
  have hTerminalInt := randomTimeFiniteExtension_integrable_of_stoppedUI M R
    hRFinite hUI
  let gLimit : Ω → ℝ := A.indicator
    (fun ω => M (randomTimeFiniteExtension R ω) ω)
  have hEventMeas (n : ℕ) : MeasurableSet[mΩ] (randomTimeEvent S A n) := by
    exact hA.inter ((ℱ.le n) _ (hS n))
  have hApproxUI : UniformIntegrable (randomTimeStoppedOnEvent M R S A) 1 μ :=
    uniformIntegrable_indicator_family_ae
      (fun n ω => M (randomTimeTruncation R n ω) ω)
      (randomTimeEvent S A) hEventMeas hUI
  have hApproxInt (n : ℕ) : Integrable
      (randomTimeStoppedOnEvent M R S A n) μ := by
    rw [randomTimeStoppedOnEvent, integrable_indicator_iff (hEventMeas n)]
    exact (memLp_one_iff_integrable.mp (hUI.memLp n)).integrableOn
  have hLimitLp : MemLp gLimit 1 μ :=
    memLp_one_iff_integrable.mpr (hTerminalInt.indicator hA)
  have hAE : ∀ᵐ ω ∂μ,
      Tendsto (fun n => randomTimeStoppedOnEvent M R S A n ω) atTop
        (𝓝 (gLimit ω)) := by
    filter_upwards [hSFinite, hRFinite] with ω hSω hRω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hSω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hRω
    by_cases hωA : ω ∈ A
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_atTop.2 ⟨max s r, fun n hn => hn⟩] with n hn
      have hnS : s ≤ n := le_trans (le_max_left s r) hn
      have hnR : r ≤ n := le_trans (le_max_right s r) hn
      have hRtrunc : randomTimeTruncation R n ω = r := by
        change min n (WithTop.untopD n (R ω)) = r
        rw [← hr]
        rw [WithTop.untopD_coe]
        exact Nat.min_eq_right hnR
      have hSle : S ω ≤ n := by
        rw [← hs]
        exact WithTop.coe_le_coe.mpr hnS
      simp [randomTimeStoppedOnEvent, randomTimeEvent, gLimit,
        hωA, hSle, hRtrunc]
      change M (randomTimeFiniteExtension R ω) ω = M r ω
      rw [randomTimeFiniteExtension, ← hr, WithTop.untopD_coe]
    · simp [randomTimeStoppedOnEvent, randomTimeEvent, gLimit, hωA]
  have hL1 : Tendsto
      (fun n => eLpNorm (randomTimeStoppedOnEvent M R S A n - gLimit) 1 μ)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => hApproxUI.aestronglyMeasurable n) hLimitLp
      hApproxUI.unifIntegrable hAE
  have hIntegrals := tendsto_integral_of_L1' gLimit
    (Filter.Eventually.of_forall hApproxInt) hL1
  simpa [gLimit, randomTimeStoppedOnEvent, randomTimeEvent,
    integral_indicator hA] using hIntegrals

/-- The source set-integral identity for a.s.-finite stopping times. The
bounded truncations are represented by `randomTimeTruncation`; the terminal
values use `randomTimeFiniteExtension`, so no value at infinity is silently
assigned. -/
theorem setIntegral_randomStopping_ui_aeFinite
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (S T : Ω → WithTop ℕ)
    (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hSFinite : ∀ᵐ ω ∂μ, S ω ≠ ⊤)
    (hTFinite : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSUI : randomTimeStoppedUI μ M S)
    (hTUI : randomTimeStoppedUI μ M T)
    (A : Set Ω) (hA : MeasurableSet[hS.measurableSpace] A) :
    ∫ ω in A, M (randomTimeFiniteExtension S ω) ω ∂μ =
      ∫ ω in A, M (randomTimeFiniteExtension T ω) ω ∂μ := by
  let Aapprox : ℕ → Set Ω := randomTimeEvent S A
  have hAambient : MeasurableSet[mΩ] A := hS.measurableSpace_le A hA
  have hAapprox (N : ℕ) : MeasurableSet[mΩ] (Aapprox N) := by
    exact hAambient.inter ((ℱ.le N) _ (hS N))
  have hIntegralBounded (N : ℕ) :
      ∫ ω in Aapprox N,
          M (randomTimeTruncation S N ω) ω ∂μ =
        ∫ ω in Aapprox N,
          M (randomTimeTruncation T N ω) ω ∂μ := by
    let Sapprox : Ω → ℕ := randomTimeTruncation S N
    let Tapprox : Ω → ℕ := randomTimeTruncation T N
    have hSapproxStop : IsStoppingTime ℱ
        (fun ω => (Sapprox ω : WithTop ℕ)) := by
      convert hS.min_const N using 1
      funext ω
      exact randomTimeTruncation_cast_eq_min S N ω
    have hTapproxStop : IsStoppingTime ℱ
        (fun ω => (Tapprox ω : WithTop ℕ)) := by
      convert hT.min_const N using 1
      funext ω
      exact randomTimeTruncation_cast_eq_min T N ω
    have hSapproxMeas (k : ℕ) : MeasurableSet[ℱ k] {ω | Sapprox ω ≤ k} := by
      simpa using hSapproxStop k
    have hTapproxMeas (k : ℕ) : MeasurableSet[ℱ k] {ω | Tapprox ω ≤ k} := by
      simpa using hTapproxStop k
    have hAapproxSigma :
        MeasurableSet[hSapproxStop.measurableSpace] (Aapprox N) := by
      rw [hSapproxStop.measurableSet]
      refine ⟨hA.1.inter ((le_iSup ℱ N) _ (hS N)), ?_⟩
      intro k
      by_cases hkn : k < N
      · have hEq : Aapprox N ∩ {ω | Sapprox ω ≤ k} =
            A ∩ {ω | S ω ≤ k} := by
          ext ω
          cases hω : S ω with
          | top => simp [Aapprox, randomTimeEvent, Sapprox,
              randomTimeTruncation, hω]
          | coe s =>
              have hu : WithTop.untopD N (↑s : WithTop ℕ) = s :=
                WithTop.untopD_coe _ _
              have htime : min N s ≤ k ↔ s ≤ k := by
                rw [min_le_iff]
                constructor
                · rintro (hNk | hsk)
                  · omega
                  · exact hsk
                · intro hsk
                  exact Or.inr hsk
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
                Aapprox, randomTimeEvent]
              rw [hω]
              have htimeCast : Sapprox ω ≤ k ↔ s ≤ k := by
                change min N (WithTop.untopD N (S ω)) ≤ k ↔ s ≤ k
                simpa [hω, hu] using htime
              constructor
              · rintro ⟨⟨hAω, hsN⟩, hStop⟩
                exact ⟨hAω, WithTop.coe_le_coe.mpr (htimeCast.mp hStop)⟩
              · rintro ⟨hAω, hsk⟩
                have hskNat : s ≤ k := WithTop.coe_le_coe.mp hsk
                refine ⟨⟨hAω, WithTop.coe_le_coe.mpr
                  (le_trans hskNat (Nat.le_of_lt hkn))⟩, ?_⟩
                exact htimeCast.mpr hskNat
        have hMeas : MeasurableSet[ℱ k]
            (Aapprox N ∩ {ω | Sapprox ω ≤ k}) := by
          rw [hEq]
          exact hA.2 k
        simpa using hMeas
      · have hEq : Aapprox N ∩ {ω | Sapprox ω ≤ k} = Aapprox N := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · exact fun h => h.1
          · intro hω
            exact ⟨hω, le_trans (min_le_left N _) (Nat.le_of_not_gt hkn)⟩
        have hMeas : MeasurableSet[ℱ k]
            (Aapprox N ∩ {ω | Sapprox ω ≤ k}) := by
          rw [hEq]
          exact (ℱ.mono (Nat.le_of_not_gt hkn)) _
            (by simpa [Aapprox, randomTimeEvent] using hA.2 N)
        simpa using hMeas
    have hSTapprox : ∀ᵐ ω ∂μ, Sapprox ω ≤ Tapprox ω := by
      filter_upwards [hST] with ω hω
      have hmin : (Sapprox ω : WithTop ℕ) ≤ (Tapprox ω : WithTop ℕ) := by
        rw [randomTimeTruncation_cast_eq_min S N ω,
          randomTimeTruncation_cast_eq_min T N ω]
        simpa [min_comm] using min_le_min_left (N : WithTop ℕ) hω
      exact WithTop.coe_le_coe.mp hmin
    have hTapproxBound : ∀ᵐ ω ∂μ, Tapprox ω ≤ N := by
      filter_upwards with ω
      exact min_le_left N _
    have hCE := randomStopping_condExp_bounded μ ℱ M hM
      Sapprox Tapprox hSapproxMeas hTapproxMeas hSTapprox N hTapproxBound
    have hTapproxInt : Integrable (fun ω => M (Tapprox ω) ω) μ :=
      (bounded_stopping_integral_eq μ ℱ M hM Tapprox hTapproxMeas N
        (Filter.Eventually.of_forall fun ω => min_le_left N _)).1
    calc
      ∫ ω in Aapprox N, M (Sapprox ω) ω ∂μ =
          ∫ ω in Aapprox N,
            μ[fun ω => M (Tapprox ω) ω | hSapproxStop.measurableSpace] ω ∂μ := by
        apply setIntegral_congr_ae (hAapprox N)
        filter_upwards [hCE.symm] with ω hω hmem
        exact hω
      _ = ∫ ω in Aapprox N, M (Tapprox ω) ω ∂μ :=
        setIntegral_condExp hSapproxStop.measurableSpace_le hTapproxInt
          hAapproxSigma
  have hSLimit := randomTimeStoppedOnEvent_integral_tendsto
    μ ℱ M S S A hAambient hS hSFinite hSFinite hSUI
  have hTLimit := randomTimeStoppedOnEvent_integral_tendsto
    μ ℱ M T S A hAambient hS hSFinite hTFinite hTUI
  have hEqualIntegrals (N : ℕ) :
      (∫ ω, randomTimeStoppedOnEvent M S S A N ω ∂μ) =
        ∫ ω, randomTimeStoppedOnEvent M T S A N ω ∂μ := by
    change (∫ ω, (Aapprox N).indicator
        (fun ω => M (randomTimeTruncation S N ω) ω) ω ∂μ) =
      ∫ ω, (Aapprox N).indicator
        (fun ω => M (randomTimeTruncation T N ω) ω) ω ∂μ
    rw [integral_indicator (hAapprox N), integral_indicator (hAapprox N)]
    exact hIntegralBounded N
  exact tendsto_nhds_unique
    (hSLimit.congr' (Filter.Eventually.of_forall hEqualIntegrals)) hTLimit

/-- Conditional-expectation form of the a.s.-finite UI result. The terminal
values use the explicit `untopD 0` extension; their strong measurability is
obtained almost everywhere from the stopped-value representative, using only
the a.s.-finiteness assumptions. -/
theorem randomStopping_condExp_ui_aeFinite
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (S T : Ω → WithTop ℕ)
    (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hSFinite : ∀ᵐ ω ∂μ, S ω ≠ ⊤)
    (hTFinite : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSUI : randomTimeStoppedUI μ M S)
    (hTUI : randomTimeStoppedUI μ M T) :
    μ[fun ω => M (randomTimeFiniteExtension T ω) ω |
      hS.measurableSpace] =ᵐ[μ]
      fun ω => M (randomTimeFiniteExtension S ω) ω := by
  have hTInt := randomTimeFiniteExtension_integrable_of_stoppedUI
    M T hTFinite hTUI
  have hSInt := randomTimeFiniteExtension_integrable_of_stoppedUI
    M S hSFinite hSUI
  have hSstopMeas : Measurable[hS.measurableSpace]
      (MeasureTheory.stoppedValue M S) :=
    measurable_stoppedValue hM.stronglyAdapted.isStronglyProgressive_of_discrete hS
  have hSextension_ae :
      (fun ω => M (randomTimeFiniteExtension S ω) ω) =ᵐ[μ]
        MeasureTheory.stoppedValue M S := by
    filter_upwards [hSFinite] with ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
    change M (WithTop.untopD 0 (S ω)) ω = M (S ω).untopA ω
    rw [← hn]
    change M (WithTop.untopD 0 (↑n : WithTop ℕ)) ω =
      M (WithTop.untopD (Classical.arbitrary ℕ) (↑n : WithTop ℕ)) ω
    rfl
  have hSmeas : AEStronglyMeasurable[hS.measurableSpace]
      (fun ω => M (randomTimeFiniteExtension S ω) ω) μ :=
    hSstopMeas.aestronglyMeasurable.congr hSextension_ae.symm
  have hSetIntegral : ∀ A : Set Ω, MeasurableSet[hS.measurableSpace] A →
      ∫ ω in A, M (randomTimeFiniteExtension S ω) ω ∂μ =
        ∫ ω in A, M (randomTimeFiniteExtension T ω) ω ∂μ := by
    intro A hA
    exact setIntegral_randomStopping_ui_aeFinite μ ℱ M hM S T hS hT
      hSFinite hTFinite hST hSUI hTUI A hA
  have hCE := ae_eq_condExp_of_forall_setIntegral_eq hS.measurableSpace_le
    hTInt (fun A hA hAfin => hSInt.integrableOn)
    (fun A hA hAfin => hSetIntegral A hA)
    hSmeas
  exact hCE.symm

end ProSto.Martingales
