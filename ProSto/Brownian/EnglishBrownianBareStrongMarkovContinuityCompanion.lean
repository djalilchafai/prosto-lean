import ProSto.Brownian.EnglishBrownianBareStrongMarkovModel

/-! The intended inherited-continuity reading retains the accepted full
unbounded strong-Markov AE companion. No boundedness, integrability of T,
completion or everywhere-continuous-path hypothesis is added. The explicit
positive finite-stop probability is the conditioning domain in the French
source. Raw stopped-time measurability is not silently asserted. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem englishFiltered_inherited_continuity_strong_markov_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hb : IsEnglishFilteredBrownianBare d P F B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hpos : 0<P {ω | T ω<∞}) :
    AEMeasurable (sourceBrownianStoppedFuture B T) P ∧
    AEStronglyMeasurable[sourcePoissonStoppingSigma F T hT] (sourceBrownianStoppedValue B T) P ∧
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma F T hT] A →
      (P.restrict (A ∩ {ω | T ω<∞})).map (sourceBrownianStoppedShift B T)=
        P (A ∩ {ω | T ω<∞}) • P.map (fun ω t => B t ω)) ∧
    HasLaw (sourceBrownianStoppedShift B T) (P.map (fun ω t => B t ω))
      (ProbabilityTheory.cond P {ω | T ω<∞}) ∧
    Indep (MeasurableSpace.comap (sourceBrownianStoppedShift B T) inferInstance)
      (sourcePoissonStoppingSigma F T hT) (ProbabilityTheory.cond P {ω | T ω<∞}) ∧
    IndepFun (sourceBrownianStoppedShift B T) (sourceBrownianStoppedValue B T)
      (ProbabilityTheory.cond P {ω | T ω<∞}) ∧
    (∀ᵐ ω ∂ProbabilityTheory.cond P {ω | T ω<∞}, Continuous (sourceBrownianStoppedShift B T ω)) ∧
    (∀ ω, sourceBrownianStoppedShift B T ω 0=0) := by
  exact bm_strong_markov_ae_companion d P F B
    (englishFilteredBrownian_continuous_companion_iff.mpr ⟨hb,hc⟩) T hT hpos

theorem englishFiltered_inherited_continuity_strong_markov_ae_finite
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hb : IsEnglishFilteredBrownianBare d P F B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hfin : ∀ᵐ ω ∂P, T ω<∞) :
    AEMeasurable (sourceBrownianStoppedFuture B T) P ∧
    AEStronglyMeasurable[sourcePoissonStoppingSigma F T hT] (sourceBrownianStoppedValue B T) P ∧
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma F T hT] A →
      (P.restrict (A ∩ {ω | T ω<∞})).map (sourceBrownianStoppedShift B T)=
        P (A ∩ {ω | T ω<∞}) • P.map (fun ω t => B t ω)) ∧
    HasLaw (sourceBrownianStoppedShift B T) (P.map (fun ω t => B t ω)) P ∧
    Indep (MeasurableSpace.comap (sourceBrownianStoppedShift B T) inferInstance)
      (sourcePoissonStoppingSigma F T hT) P ∧
    IndepFun (sourceBrownianStoppedShift B T) (sourceBrownianStoppedValue B T) P ∧
    (∀ᵐ ω ∂P, Continuous (sourceBrownianStoppedShift B T ω)) ∧
    (∀ ω, sourceBrownianStoppedShift B T ω 0=0) := by
  have he : {ω | T ω<∞}=ᵐ[P] univ := by
    filter_upwards [hfin] with ω hω
    simp [hω]
  have hprob : P {ω | T ω<∞}=1 := by rw [measure_congr he,measure_univ]
  have hcond : ProbabilityTheory.cond P {ω | T ω<∞}=P := by
    rw [ProbabilityTheory.cond,hprob,inv_one,one_smul]
    exact Measure.restrict_eq_self_of_ae_mem (s := {ω | T ω<∞}) hfin
  simpa only [hcond] using
    englishFiltered_inherited_continuity_strong_markov_companion d P F B hb hc T hT (by rw [hprob];norm_num)

/-- The source's AE-finite first case has the literal event A, with no
intersection or positivity restriction on that past event. -/
theorem englishFiltered_inherited_continuity_ae_finite_event_factorization
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hb : IsEnglishFilteredBrownianBare d P F B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hfin : ∀ᵐ ω ∂P, T ω<∞)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma F T hT] A) :
    (P.restrict A).map (sourceBrownianStoppedShift B T)=P A • P.map (fun ω t => B t ω) := by
  have h := englishFiltered_inherited_continuity_strong_markov_ae_finite d P F B hb hc T hT hfin
  have hRaw := h.2.2.1 A hA
  have he : A ∩ {ω | T ω<∞}=ᵐ[P] A := by
    filter_upwards [hfin] with ω hω
    simp [hω]
  rw [Measure.restrict_congr_set he,measure_congr he] at hRaw
  exact hRaw

theorem englishFiltered_inherited_continuity_dyadic_limits
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (_hb : IsEnglishFilteredBrownianBare d P F B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (T : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P,
      (∀ u, Tendsto (fun n => sourceBrownianStoppedFuture B (poissonStoppingDyadic T n) ω u)
        atTop (𝓝 (sourceBrownianStoppedFuture B T ω u))) ∧
      (∀ u, Tendsto (fun n => sourceBrownianStoppedShift B (poissonStoppingDyadic T n) ω u)
        atTop (𝓝 (sourceBrownianStoppedShift B T ω u))) := by
  filter_upwards [hc] with ω hω
  exact ⟨fun u => sourceBrownianStoppedFuture_dyadic_tendsto B T ω hω u,
    fun u => sourceBrownianStoppedShift_dyadic_tendsto B T ω hω u⟩

end ProSto.Brownian
