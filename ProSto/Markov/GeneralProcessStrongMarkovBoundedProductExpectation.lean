import ProSto.Markov.GeneralProcessStrongMarkovStoppedEventLIntegral
import Mathlib.Probability.Independence.Integration

/-!
# Independence under the endpoint-conditioned law

Source: `ch-markov.tex:647–651`, the last formula for bounded `F_T`-measurable
Z and bounded future-path tests. First construct the probability measure
conditioned on `H={T<∞,X_T=x}`. The already proved factorization for every
`A∈F_T` implies that the shifted future path and every `F_T`-measurable real
variable are independent under this conditional measure. The integral
factorization for bounded tests is then supplied by Mathlib's theorem for
independent functions. This module makes the event-to-independence step
explicit before using any integral conclusion.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Probability measure conditioned on the finite endpoint event. -/
noncomputable def generalPathEndpointConditionedMeasure
    (μ : Measure Ω) (H : Set Ω) (mH : ℝ≥0∞) : Measure Ω :=
  mH⁻¹ • μ.restrict H

/-- Under the normalized measure conditioned on `{T<∞,X_T=x}`, the shifted
path is independent of every real random variable measurable at T. The proof
uses the source factorization for all stopped-past events, not merely the
event `A=univ`. -/
theorem generalProcess_stoppedShift_indepFun
    (X : Ω → ℕ → E) (hX : Measurable X)
    (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ z, ∑' y, P z y = 1)
    (hInitial : ∀ z, μ {ω | X ω 0 = z} = ν z)
    (hMarkov : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
      μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} ≠ 0 →
        μ {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧
              X ω (n + 1) = y} /
          μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} =
            P (a (Fin.last n)) y)
    (default x : E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (hPositive : μ (generalPathStoppedAtEndpoint X T Set.univ x) ≠ 0)
    (Z : Ω → ℝ) (hZ : Measurable[hT.measurableSpace] Z) :
    (generalPathRandomTimeShift X T default) ⟂ᵢ[
      generalPathEndpointConditionedMeasure μ
        (generalPathStoppedAtEndpoint X T Set.univ x)
        (μ (generalPathStoppedAtEndpoint X T Set.univ x))] Z := by
  classical
  let H := generalPathStoppedAtEndpoint X T Set.univ x
  let shift := generalPathRandomTimeShift X T default
  let μH := generalPathEndpointConditionedMeasure μ H (μ H)
  let source := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
    P hP default
  have hPathLaw := generalProcess_map_eq_constructCm_of_markovCondition
    X hX μ ν hν P hP hInitial hMarkov default
  have hTop : μ H ≠ ⊤ := by
    have hBound : μ H ≤ 1 := by
      calc
        μ H ≤ μ Set.univ := measure_mono (Set.subset_univ H)
        _ = 1 := measure_univ
    exact ne_of_lt (lt_of_le_of_lt hBound (by norm_num))
  have hμHUniv : μH Set.univ = 1 := by
    simp [μH, generalPathEndpointConditionedMeasure, H,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply,
      ENNReal.inv_mul_cancel hPositive hTop]
  haveI : IsProbabilityMeasure μH := ⟨hμHUniv⟩
  have hShift : Measurable shift := measurable_generalPathRandomTimeShift
    X hXcoord T hT default
  have hZAmbient : Measurable Z := by
    intro s hs
    exact hT.measurableSpace_le (Z ⁻¹' s) (hZ hs)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro B C hB hC
  let A := Z ⁻¹' C
  have hA : MeasurableSet[hT.measurableSpace] A := hZ hC
  have hImageA := generalPathStoppedShift_measure_eq X hXcoord hX μ
    (Measure.map X μ) ν hν P hP default x rfl hPathLaw T hT A hA
  have hImageUniv := generalPathStoppedShift_measure_eq X hXcoord hX μ
    (Measure.map X μ) ν hν P hP default x rfl hPathLaw T hT
      Set.univ MeasurableSet.univ
  let HA := generalPathStoppedAtEndpoint X T A x
  have hEvalA : μ ((shift ⁻¹' B) ∩ HA) = μ HA * source B := by
    have hEval := congrArg (fun ρ : Measure (ℕ → E) => ρ B) hImageA
    rw [Measure.smul_apply, smul_eq_mul] at hEval
    rw [Measure.map_apply hShift hB, Measure.restrict_apply (hB.preimage hShift)] at hEval
    simpa [HA, generalPathStoppedAtEndpoint, A, source] using hEval
  have hEvalUniv : μ ((shift ⁻¹' B) ∩ H) = μ H * source B := by
    have hEval := congrArg (fun ρ : Measure (ℕ → E) => ρ B) hImageUniv
    rw [Measure.smul_apply, smul_eq_mul] at hEval
    rw [Measure.map_apply hShift hB, Measure.restrict_apply (hB.preimage hShift)] at hEval
    simpa [H, generalPathStoppedAtEndpoint, source] using hEval
  have hμHJoint : μH ((shift ⁻¹' B) ∩ (Z ⁻¹' C)) =
      source B * (μ H)⁻¹ * μ HA := by
    simp only [μH, generalPathEndpointConditionedMeasure, Measure.smul_apply,
      smul_eq_mul]
    rw [Measure.restrict_apply ((hB.preimage hShift).inter (hZAmbient hC))]
    rw [show ((shift ⁻¹' B) ∩ Z ⁻¹' C) ∩ H =
        (shift ⁻¹' B) ∩ HA by
          ext ω
          simp [HA, A, generalPathStoppedAtEndpoint, H, Set.inter_assoc]]
    rw [hEvalA]
    simp [HA, generalPathStoppedAtEndpoint, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm]
  have hμHShift : μH (shift ⁻¹' B) = source B := by
    simp only [μH, generalPathEndpointConditionedMeasure, Measure.smul_apply,
      smul_eq_mul]
    rw [Measure.restrict_apply (hB.preimage hShift)]
    rw [hEvalUniv]
    calc
      (μ H)⁻¹ * (μ H * source B) =
          ((μ H)⁻¹ * μ H) * source B := by rw [← mul_assoc]
      _ = source B := by rw [ENNReal.inv_mul_cancel hPositive hTop]; simp
  have hμHZ : μH (Z ⁻¹' C) = μ HA / μ H := by
    simp only [μH, generalPathEndpointConditionedMeasure, Measure.smul_apply,
      smul_eq_mul]
    rw [Measure.restrict_apply (hZAmbient hC)]
    simp [HA, A, generalPathStoppedAtEndpoint, H, div_eq_mul_inv,
      mul_comm]
  rw [hμHJoint, hμHShift, hμHZ]
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Integral formulation of the source's last factorization. Since f and Z
are bounded in the course, they are integrable under the conditioned
probability measure; Mathlib's independence integral theorem then gives the
factorization. The statement is written with the conditional probability
measure `μH` on Ω and the canonical path law from x. -/
theorem generalProcess_stoppedShift_integral_product
    (X : Ω → ℕ → E) (hX : Measurable X)
    (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ z, ∑' y, P z y = 1)
    (hInitial : ∀ z, μ {ω | X ω 0 = z} = ν z)
    (hMarkov : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
      μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} ≠ 0 →
        μ {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧
              X ω (n + 1) = y} /
          μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} =
            P (a (Fin.last n)) y)
    (default x : E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (hPositive : μ (generalPathStoppedAtEndpoint X T Set.univ x) ≠ 0)
    (Z : Ω → ℝ) (hZ : Measurable[hT.measurableSpace] Z)
    (hZbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖Z ω‖ ≤ M)
    (f : (ℕ → E) → ℝ) (hf : Measurable f)
    (hFbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) :
    ∫ ω, f (generalPathRandomTimeShift X T default ω) * Z ω ∂
        generalPathEndpointConditionedMeasure μ
          (generalPathStoppedAtEndpoint X T Set.univ x)
          (μ (generalPathStoppedAtEndpoint X T Set.univ x)) =
      (∫ z, f z ∂ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        P hP default) *
      (∫ ω, Z ω ∂generalPathEndpointConditionedMeasure μ
        (generalPathStoppedAtEndpoint X T Set.univ x)
        (μ (generalPathStoppedAtEndpoint X T Set.univ x))) := by
  classical
  let H := generalPathStoppedAtEndpoint X T Set.univ x
  let shift := generalPathRandomTimeShift X T default
  let μH := generalPathEndpointConditionedMeasure μ H (μ H)
  let source := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
    P hP default
  have hPathLaw := generalProcess_map_eq_constructCm_of_markovCondition
    X hX μ ν hν P hP hInitial hMarkov default
  have hTop : μ H ≠ ⊤ := by
    have hBound : μ H ≤ 1 := by
      calc
        μ H ≤ μ Set.univ := measure_mono (Set.subset_univ H)
        _ = 1 := measure_univ
    exact ne_of_lt (lt_of_le_of_lt hBound (by norm_num))
  have hμHUniv : μH Set.univ = 1 := by
    simp [μH, generalPathEndpointConditionedMeasure, H,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply,
      ENNReal.inv_mul_cancel hPositive hTop]
  haveI : IsProbabilityMeasure μH := ⟨hμHUniv⟩
  have hShift : Measurable shift := measurable_generalPathRandomTimeShift
    X hXcoord T hT default
  have hZAmbient : Measurable Z := by
    intro s hs
    exact hT.measurableSpace_le (Z ⁻¹' s) (hZ hs)
  have hImageUniv := generalPathStoppedShift_measure_eq X hXcoord hX μ
    (Measure.map X μ) ν hν P hP default x rfl hPathLaw T hT
      Set.univ MeasurableSet.univ
  have hEvalH (B : Set (ℕ → E)) (hB : MeasurableSet B) :
      μ (shift ⁻¹' B ∩ H) = μ H * source B := by
    have hEval := congrArg (fun ρ : Measure (ℕ → E) => ρ B) hImageUniv
    rw [Measure.smul_apply, smul_eq_mul] at hEval
    rw [Measure.map_apply hShift hB, Measure.restrict_apply (hB.preimage hShift)] at hEval
    simpa [H, generalPathStoppedAtEndpoint, source] using hEval
  have hMapLaw : Measure.map shift μH = source := by
    ext B hB
    simp only [μH, generalPathEndpointConditionedMeasure, Measure.smul_apply,
      smul_eq_mul, Measure.map_apply hShift hB]
    rw [Measure.restrict_apply (hB.preimage hShift), hEvalH B hB]
    calc
      (μ H)⁻¹ * (μ H * source B) =
          ((μ H)⁻¹ * μ H) * source B := by rw [← mul_assoc]
      _ = source B := by rw [ENNReal.inv_mul_cancel hPositive hTop]; simp
  have hIndep := generalProcess_stoppedShift_indepFun X hX hXcoord μ ν hν
    P hP hInitial hMarkov default x T hT hPositive Z hZ
  obtain ⟨Mz, hMz0, hMz⟩ := hZbound
  have hZIntegrable : Integrable Z μH := by
    apply Integrable.mono' (integrable_const Mz) hZAmbient.aestronglyMeasurable
    filter_upwards with ω
    exact hMz ω
  obtain ⟨Mf, hMf0, hMf⟩ := hFbound
  have hFShiftIntegrable : Integrable (fun ω => f (shift ω)) μH := by
    apply Integrable.mono' (integrable_const Mf)
      (hf.comp hShift).aestronglyMeasurable
    filter_upwards with ω
    exact hMf (shift ω)
  have hProduct :=
    (indepFun_iff_integral_comp_mul (hfm := hShift) (hgm := hZAmbient)).1 hIndep
      hf measurable_id hFShiftIntegrable hZIntegrable
  have hFutureIntegral :
      ∫ ω, f (shift ω) ∂μH = ∫ z, f z ∂source := by
    calc
      ∫ ω, f (shift ω) ∂μH = ∫ z, f z ∂Measure.map shift μH :=
        (integral_map hShift.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ z, f z ∂source := by rw [hMapLaw]
  convert hProduct.trans
    (congrArg (fun q : ℝ => q * ∫ ω, Z ω ∂μH) hFutureIntegral) using 1 <;> rfl

end ProSto.Markov
