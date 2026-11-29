import ProSto.Conditioning.DiscreteBernoulliEventAlgebra
import ProSto.Conditioning.DiscreteConditionalProbabilityRatioSource
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The two-atom conditional expectation formulas from
`ch-conditionnement.tex:claim-1219-180` (lines 1219–1239). Equalities to
conditional expectation are explicitly almost-everywhere; event-conditioned
means are used under the source's strict positive-mass assumptions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceMeanOnEvent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (A : Set Ω) : ℝ :=
  (∫ ω in A, X ω ∂P) / P.real A

def sourceTwoAtomConditionalMean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ => sourceMeanOnEvent P X A) +
    Aᶜ.indicator (fun _ => sourceMeanOnEvent P X Aᶜ)

theorem sourceTwoAtom_condExp_formula
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P)
    (A : Set Ω) (hA : MeasurableSet[mΩ] A)
    (hA0 : 0 < P A) (hA1 : P A < 1) :
    sourceTwoAtomConditionalMean P X A =ᵐ[P]
      P[X | MeasurableSpace.comap (sourceBernoulliObservation A) inferInstance] := by
  let F := sourceTwoAtomConditionalMean P X A
  have hAc : MeasurableSet[mΩ] Aᶜ := hA.compl
  have hpA : 0 < P.real A := ENNReal.toReal_pos (ne_of_gt hA0) (measure_ne_top P A)
  have hPAc : 0 < P Aᶜ := by
    have hsum : P A + P Aᶜ = 1 := by
      rw [measure_add_measure_compl (μ := P) hA, measure_univ]
    apply pos_iff_ne_zero.mpr
    intro hz
    have : P A = 1 := by simpa [hz] using hsum
    exact (ne_of_lt hA1) this
  have hpAc : 0 < P.real Aᶜ := ENNReal.toReal_pos (ne_of_gt hPAc) (measure_ne_top P Aᶜ)
  have hObs : Measurable (sourceBernoulliObservation A) := measurable_const.indicator hA
  have hle : MeasurableSpace.comap (sourceBernoulliObservation A) inferInstance ≤ mΩ := hObs.comap_le
  have hFmeas : Measurable[MeasurableSpace.comap (sourceBernoulliObservation A) inferInstance] F := by
    rw [sourceBernoulliObservation_comap]
    dsimp [F, sourceTwoAtomConditionalMean]
    exact (measurable_const.indicator
      (MeasurableSpace.measurableSet_generateFrom (show A ∈ ({A} : Set (Set Ω)) by simp))).add
      (measurable_const.indicator
      (MeasurableSpace.measurableSet_generateFrom
        (show A ∈ ({A} : Set (Set Ω)) by simp)).compl)
  have hFint : Integrable F P := by
    dsimp [F, sourceTwoAtomConditionalMean]
    exact (integrable_const _).indicator hA |>.add ((integrable_const _).indicator hAc)
  have hTestA : ∫ ω in A, F ω ∂P = ∫ ω in A, X ω ∂P := by
    have hval : ∀ ω ∈ A, F ω = sourceMeanOnEvent P X A := by
      intro ω hω
      simp [F, sourceTwoAtomConditionalMean, Set.indicator, hω]
    calc
      ∫ ω in A, F ω ∂P = ∫ ω in A, (fun _ => sourceMeanOnEvent P X A) ω ∂P := by
        apply setIntegral_congr_fun hA
        exact hval
      _ = P.real A * sourceMeanOnEvent P X A := by
        simpa [smul_eq_mul] using (setIntegral_const (μ := P) (s := A)
          (sourceMeanOnEvent P X A))
      _ = ∫ ω in A, X ω ∂P := by
        dsimp [sourceMeanOnEvent]
        field_simp [ne_of_gt hpA]
  have hTestAc : ∫ ω in Aᶜ, F ω ∂P = ∫ ω in Aᶜ, X ω ∂P := by
    have hval : ∀ ω ∈ Aᶜ, F ω = sourceMeanOnEvent P X Aᶜ := by
      intro ω hω
      have hnA : ω ∉ A := hω
      simp [F, sourceTwoAtomConditionalMean, Set.indicator, hnA]
    calc
      ∫ ω in Aᶜ, F ω ∂P = ∫ ω in Aᶜ, (fun _ => sourceMeanOnEvent P X Aᶜ) ω ∂P := by
        apply setIntegral_congr_fun hAc
        exact hval
      _ = P.real Aᶜ * sourceMeanOnEvent P X Aᶜ := by
        simpa [smul_eq_mul] using (setIntegral_const (μ := P) (s := Aᶜ)
          (sourceMeanOnEvent P X Aᶜ))
      _ = ∫ ω in Aᶜ, X ω ∂P := by
        dsimp [sourceMeanOnEvent]
        field_simp [ne_of_gt hpAc]
  have hTest : ∀ s, MeasurableSet[MeasurableSpace.comap (sourceBernoulliObservation A) inferInstance] s →
      P s < ∞ → ∫ ω in s, F ω ∂P = ∫ ω in s, X ω ∂P := by
    intro s hs _
    rcases (sourceBernoulli_measurable_event_iff A s).mp hs with hs0 | hsA | hsAc | hsU
    · subst s
      simp
    · simpa [hsA] using hTestA
    · simpa [hsAc] using hTestAc
    · subst s
      calc
        ∫ ω in Set.univ, F ω ∂P = ∫ ω, F ω ∂P := setIntegral_univ
        _ = (∫ ω in A, F ω ∂P) + ∫ ω in Aᶜ, F ω ∂P :=
          (integral_add_compl hA hFint).symm
        _ = (∫ ω in A, X ω ∂P) + ∫ ω in Aᶜ, X ω ∂P := by rw [hTestA, hTestAc]
        _ = ∫ ω, X ω ∂P := integral_add_compl hA hX
        _ = ∫ ω in Set.univ, X ω ∂P := setIntegral_univ.symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hle hX
    (fun s hs hsfin => hFint.integrableOn)
    hTest hFmeas.aestronglyMeasurable

/-- The formula's value on the fiber where the indicator is one. -/
theorem sourceTwoAtom_conditional_mean_at_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (A : Set Ω) (ω : Ω) (hω : ω ∈ A) :
    sourceTwoAtomConditionalMean P X A ω = sourceMeanOnEvent P X A := by
  simp [sourceTwoAtomConditionalMean, Set.indicator, hω]

/-- The formula's value on the fiber where the indicator is zero. -/
theorem sourceTwoAtom_conditional_mean_at_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (A : Set Ω) (ω : Ω) (hω : ω ∉ A) :
    sourceTwoAtomConditionalMean P X A ω = sourceMeanOnEvent P X Aᶜ := by
  simp [sourceTwoAtomConditionalMean, Set.indicator, hω]

/-- The conditional mean on a positive-mass event is the normalized
restricted integral, equivalently the integral of `X 1_A` divided by P(A). -/
theorem sourceConditionalMeanOnEvent_eq_indicator_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (A : Set Ω) (hA : MeasurableSet A) (hP : 0 < P A) :
    sourceMeanOnEvent P X A =
      (∫ ω, A.indicator X ω ∂P) / P.real A := by
  simp [sourceMeanOnEvent, integral_indicator hA]

/-- For an indicator input, the conditional mean on A is the conditional
probability `P[B | A]` (in ENNReal, so the real mean is cast with `ofReal`). -/
theorem sourceConditionalMean_indicator_eq_conditionalProbability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPA : 0 < P A) :
    sourceMeanOnEvent P (B.indicator (fun _ => (1 : ℝ))) A = (P[B | A]).toReal := by
  have hratio := discrete_conditional_probability_ratio_source P
    (B.indicator (fun _ => (1 : ℝ))) (A.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hB) (measurable_const.indicator hA) 1 1 ?_
  · have hnum : ∫ ω in A, B.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real (A ∩ B) := by
      calc
        ∫ ω in A, B.indicator (fun _ => (1 : ℝ)) ω ∂P =
            ∫ ω, A.indicator (B.indicator (fun _ => (1 : ℝ))) ω ∂P := by
          rw [integral_indicator hA]
        _ = ∫ ω, (A ∩ B).indicator (fun _ => (1 : ℝ)) ω ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;>
            simp [Set.indicator, hωA, hωB]
        _ = P.real (A ∩ B) := by
          rw [integral_indicator (hA.inter hB)]
          simp [integral_const, smul_eq_mul]
    have hmean : sourceMeanOnEvent P (B.indicator (fun _ => (1 : ℝ))) A =
        P.real (A ∩ B) / P.real A := by
      simp [sourceMeanOnEvent, hnum]
    have hratioReal := congrArg ENNReal.toReal hratio.2.2
    have hratioReal' : (P[B | A]).toReal = P.real (A ∩ B) / P.real A := by
      simpa [measureReal_def, ENNReal.toReal_div, Set.inter_comm] using hratioReal
    rw [hmean, hratioReal'.symm]
  · rw [show {ω | A.indicator (fun _ => (1 : ℝ)) ω = 1} = A by
      ext ω
      simp [Set.indicator]]
    exact hPA

end ProSto.Conditioning
