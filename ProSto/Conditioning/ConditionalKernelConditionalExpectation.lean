import ProSto.Conditioning.ConditionalKernelTransportToSupport
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional kernels as conditional expectations

Source: `ch-conditionnement.tex`, `loicond`, immediately after the uniqueness
argument, lines 1145–1162. We make the source's two stages explicit. First,
Tonelli's composition-product integral theorem gives the positive extended
integral identity; this is Mathlib's monotone-extension implementation of the
source's indicator/simple-function approximation. For bounded real functions,
Mathlib packages the event-integral characterization as
`condExp_prod_ae_eq_integral_condDistrib`; we use disintegration uniqueness to
replace that canonical version by the source kernel. The kernel and its
composition-product are named inputs, so this file does not redo the earlier
construction.
-/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

variable {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]

/-- The positive extended-integral formula on the rectangle `B × E`.
`Measure.setLIntegral_compProd` is the Lean realization of the source's
indicator/simple-function approximation followed by monotone convergence. -/
theorem conditionalKernel_lintegral_rectangle
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    {B : Set F} (hB : MeasurableSet B)
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p in B ×ˢ (Set.univ : Set E), φ p.2 ∂(ν ⊗ₘ K) =
      ∫⁻ y in B, ∫⁻ x, φ x ∂K y ∂ν := by
  simpa only [Prod.snd, MeasureTheory.setLIntegral_univ] using
    (Measure.setLIntegral_compProd (μ := ν) (κ := K)
    (f := fun p : F × E => φ p.2) (s := B) (t := Set.univ)
    (hφ.comp measurable_snd) hB MeasurableSet.univ)

/-- The kernel average of a positive extended-valued measurable function is
measurable as a function of the conditioning variable. -/
theorem measurable_conditionalKernel_lintegral
    (K : Kernel F E) [IsSFiniteKernel K]
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (fun y => ∫⁻ x, φ x ∂K y) := by
  exact hφ.comp measurable_snd |>.lintegral_kernel_prod_right'

/-- Extended-valued version of the conditional-expectation characterization:
the conditional kernel average and the observable have equal integrals on
every event `{fst ∈ B}`. -/
theorem conditionalKernel_positive_integral_characterization
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    {B : Set F} (hB : MeasurableSet B)
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p in Prod.fst ⁻¹' B, φ p.2 ∂(ν ⊗ₘ K) =
      ∫⁻ p in Prod.fst ⁻¹' B, (∫⁻ x, φ x ∂K p.1) ∂(ν ⊗ₘ K) := by
  have hLeft := conditionalKernel_lintegral_rectangle ν K hB φ hφ
  have hPreimage : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set E) := by
    ext p
    rcases p with ⟨y, x⟩
    simp
  have hRight :
      ∫⁻ p in Prod.fst ⁻¹' B, (∫⁻ x, φ x ∂K p.1) ∂(ν ⊗ₘ K) =
        ∫⁻ y in B, ∫⁻ x, φ x ∂K y ∂ν := by
    rw [hPreimage]
    rw [Measure.setLIntegral_compProd
      (μ := ν) (κ := K)
      (f := fun p : F × E => ∫⁻ x, φ x ∂K p.1)
      (s := B) (t := Set.univ)
      ((measurable_conditionalKernel_lintegral K φ hφ).comp measurable_fst)
      hB MeasurableSet.univ]
    simp [IsProbabilityMeasure.measure_univ]
  rw [hPreimage]
  rw [hPreimage] at hRight
  exact hLeft.trans hRight.symm

/-- For a bounded measurable real observable, the conditional expectation
given the first coordinate is the conditional-kernel average. The positive
extended-integral step above is the source's monotone approximation; Mathlib's
real characterization supplies the positive/negative-part extension, and
kernel uniqueness identifies its canonical conditional distribution with
`K` almost surely. -/
private theorem conditionalKernel_eq_condExp_bounded_core
    [StandardBorelSpace E] [Nonempty E]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (ν ⊗ₘ K)[(fun p : F × E => φ p.2) | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[ν ⊗ₘ K] fun p => ∫ x, φ x ∂K p.1 := by
  let mProd : MeasurableSpace (F × E) := inferInstance
  letI : MeasurableSpace (F × E) := mProd
  let μ : Measure[mProd] (F × E) := ν ⊗ₘ K
  let mBase : MeasurableSpace (F × E) :=
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace F)
  have hφs : StronglyMeasurable[mProd] (fun p : F × E => φ p.2) :=
    (hφ.comp measurable_snd).stronglyMeasurable
  obtain ⟨C, hC⟩ := hBound
  have hIntegrable : Integrable (fun p : F × E => φ p.2) μ := by
    apply Integrable.of_bound hφs.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun p => hC p.2
  have hDecomp : μ = μ.fst ⊗ₘ K := by
    simp [μ]
  have hKernel : ∀ᵐ y ∂μ.fst, K y = μ.condKernel y :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd K hDecomp
  have hCond := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib'
    (μ := μ) (X := Prod.fst) (Y := Prod.snd)
    (f := fun p : F × E => φ p.2)
    measurable_fst measurable_snd.aemeasurable (by
      simpa [μ, Function.comp_def] using hIntegrable)
  have hMeasK : Measurable (fun y => ∫ x, φ x ∂K y) :=
    hφ.stronglyMeasurable.integral_kernel.measurable
  have hMeasCanonical : Measurable (fun y => ∫ x, φ x ∂μ.condKernel y) :=
    hφ.stronglyMeasurable.integral_kernel.measurable
  have hAverageBase : ∀ᵐ y ∂μ.fst,
      (∫ x, φ x ∂μ.condKernel y) = ∫ x, φ x ∂K y := by
    filter_upwards [hKernel] with y hy
    exact congrArg (fun m : Measure E => ∫ x, φ x ∂m) hy.symm
  have hAverageBase' : ∀ᵐ y ∂ν,
      (∫ x, φ x ∂μ.condKernel y) = ∫ x, φ x ∂K y := by
    simpa [μ] using hAverageBase
  have hLift : ∀ᵐ p ∂μ,
      (∫ x, φ x ∂μ.condKernel p.1) = ∫ x, φ x ∂K p.1 :=
    MeasureTheory.Measure.ae_compProd_of_ae_fst K
      (measurableSet_eq_fun hMeasCanonical hMeasK) hAverageBase'
  have hAverages :
      (fun p : F × E => ∫ x, φ x ∂μ.condKernel p.1) =ᵐ[μ]
        fun p => ∫ x, φ x ∂K p.1 := by
    exact hLift
  have hCond' :
      μ[(fun p : F × E => φ p.2) | mBase] =ᵐ[μ]
        fun p => ∫ x, φ x ∂μ.condKernel p.1 := by
    simpa [mBase, ProbabilityTheory.condDistrib, Function.comp_def] using hCond
  simpa [μ, mBase] using hCond'.trans hAverages

/-- The source's bounded-real conclusion, with its stated decomposition into
positive and negative parts. Each nonnegative part is handled by the bounded
kernel/conditional-expectation identification; `condExp_sub` then recombines
them, while `integral_sub` recombines the two kernel averages. -/
theorem conditionalKernel_eq_condExp_bounded
    [StandardBorelSpace E] [Nonempty E]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (ν ⊗ₘ K)[(fun p : F × E => φ p.2) | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[ν ⊗ₘ K] fun p => ∫ x, φ x ∂K p.1 := by
  obtain ⟨C, hC⟩ := hBound
  have hC0 : 0 ≤ C := by
    obtain ⟨x⟩ := ‹Nonempty E›
    exact le_trans (norm_nonneg (φ x)) (hC x)
  let φpos : E → ℝ := fun x => max (φ x) 0
  let φneg : E → ℝ := fun x => max (-φ x) 0
  have hφpos : Measurable φpos := by
    change Measurable (fun x => max (φ x) 0)
    fun_prop
  have hφneg : Measurable φneg := by
    change Measurable (fun x => max (-φ x) 0)
    fun_prop
  have hposBound : ∀ x, ‖φpos x‖ ≤ C := by
    intro x
    change ‖max (φ x) 0‖ ≤ C
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (φ x) 0)]
    exact max_le (le_trans (le_abs_self (φ x)) (hC x)) hC0
  have hnegBound : ∀ x, ‖φneg x‖ ≤ C := by
    intro x
    change ‖max (-φ x) 0‖ ≤ C
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-φ x) 0)]
    exact max_le (le_trans (neg_le_abs (φ x)) (hC x)) hC0
  have hPos := conditionalKernel_eq_condExp_bounded_core ν K φpos hφpos ⟨C, hposBound⟩
  have hNeg := conditionalKernel_eq_condExp_bounded_core ν K φneg hφneg ⟨C, hnegBound⟩
  let μ : Measure (F × E) := ν ⊗ₘ K
  let mBase : MeasurableSpace (F × E) :=
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace F)
  have hφposInt : Integrable (fun p : F × E => φpos p.2) μ := by
    apply Integrable.of_bound (hφpos.comp measurable_snd).stronglyMeasurable.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun p => hposBound p.2
  have hφnegInt : Integrable (fun p : F × E => φneg p.2) μ := by
    apply Integrable.of_bound (hφneg.comp measurable_snd).stronglyMeasurable.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun p => hnegBound p.2
  have hCEsub := MeasureTheory.condExp_sub hφposInt hφnegInt mBase
  have hPointwise : ∀ x, φ x = φpos x - φneg x := by
    intro x
    by_cases hx : 0 ≤ φ x
    · simp [φpos, φneg, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : φ x ≤ 0 := le_of_not_ge hx
      simp [φpos, φneg, max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  have hCEcongr :
      (ν ⊗ₘ K)[(fun p : F × E => φ p.2) | mBase] =ᵐ[μ]
        (ν ⊗ₘ K)[(fun p : F × E => φpos p.2 - φneg p.2) | mBase] := by
    apply MeasureTheory.condExp_congr_ae
    filter_upwards [] with p
    exact congrArg (fun r : ℝ => r) (hPointwise p.2)
  have hAverageSplit :
      (fun p : F × E => ∫ x, φpos x ∂K p.1 - ∫ x, φneg x ∂K p.1) =ᵐ[μ]
        fun p => ∫ x, φ x ∂K p.1 := by
    filter_upwards [] with p
    have hPosK : Integrable φpos (K p.1) := by
      apply Integrable.of_bound hφpos.stronglyMeasurable.aestronglyMeasurable C
      exact Filter.Eventually.of_forall hposBound
    have hNegK : Integrable φneg (K p.1) := by
      apply Integrable.of_bound hφneg.stronglyMeasurable.aestronglyMeasurable C
      exact Filter.Eventually.of_forall hnegBound
    calc
      ∫ x, φpos x ∂K p.1 - ∫ x, φneg x ∂K p.1
          = ∫ x, (φpos x - φneg x) ∂K p.1 := (integral_sub hPosK hNegK).symm
      _ = ∫ x, φ x ∂K p.1 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => (hPointwise x).symm
  have hParts :
      (ν ⊗ₘ K)[(fun p : F × E => φpos p.2) | mBase] -
        (ν ⊗ₘ K)[(fun p : F × E => φneg p.2) | mBase] =ᵐ[μ]
          fun p => ∫ x, φpos x ∂K p.1 - ∫ x, φneg x ∂K p.1 :=
    hPos.sub hNeg
  exact hCEcongr.trans (hCEsub.trans (hParts.trans hAverageSplit))

/-- Source-facing form on a joint law. `hJoint` is the disintegration identity
for the source law of `(Y,X)`; the theorem above proves the conditional
expectation formula for this very kernel after rewriting by that identity. -/
theorem conditionalKernel_eq_condExp_of_jointLaw
    [StandardBorelSpace E] [Nonempty E]
    (ρ : Measure (F × E))
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : ρ = ν ⊗ₘ K)
    (φ : E → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    ρ[(fun p : F × E => φ p.2) | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[ρ] fun p => ∫ x, φ x ∂K p.1 := by
  rw [hJoint]
  exact conditionalKernel_eq_condExp_bounded ν K φ hφ hBound

/-- The source transport proves equality on every measurable rectangle. This
π-system extension upgrades those identities to the joint-law identity needed
by the conditional-expectation theorem. -/
theorem jointMeasureOnSupport_eq_compProd
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (hz₀ : z₀ ∈ D) (h : E ≃ᵐ D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0) :
    jointMeasureOnSupport ρ D h =
      jointFirstMarginal ρ ⊗ₘ transportedConditionalKernel ρ z₀ D hD h := by
  let K := transportedConditionalKernel ρ z₀ D hD h
  let ν := jointFirstMarginal ρ
  let C : Set (Set (F × E)) :=
    image2 (· ×ˢ ·) {B : Set F | MeasurableSet B} {A : Set E | MeasurableSet A}
  letI : IsProbabilityMeasure (jointMeasureOnSupport ρ D h) :=
    jointMeasureOnSupport_isProbabilityMeasure ρ D hD h hSupport
  letI : IsProbabilityMeasure ν := by
    dsimp [ν, jointFirstMarginal]
    infer_instance
  letI : IsMarkovKernel K :=
    transportedConditionalKernel_isMarkovKernel ρ z₀ D hD hz₀ h
  refine MeasureTheory.ext_of_generate_finite C
    generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · intro s hs
    rcases Set.mem_image2.mp hs with ⟨B, hB, A, hA, rfl⟩
    rw [jointMeasureOnSupport_rectangle ρ z₀ D hD h hSupport hB hA]
    exact (Measure.compProd_apply_prod hB hA).symm
  · simp

/-- `loicond` identification specialized to the transported kernel from the
preceding support/disintegration argument. The full joint law equality is
derived from its rectangle formula above, rather than assumed here. -/
theorem transportedConditionalKernel_eq_condExp_bounded
    [StandardBorelSpace E] [Nonempty E]
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (hz₀ : z₀ ∈ D) (h : E ≃ᵐ D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0)
    (φ : E → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (jointMeasureOnSupport ρ D h)[(fun p : F × E => φ p.2) |
      MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[jointMeasureOnSupport ρ D h] fun p =>
        ∫ x, φ x ∂transportedConditionalKernel ρ z₀ D hD h p.1 := by
  letI : IsProbabilityMeasure (jointMeasureOnSupport ρ D h) :=
    jointMeasureOnSupport_isProbabilityMeasure ρ D hD h hSupport
  letI : IsProbabilityMeasure (jointFirstMarginal ρ) := by
    dsimp [jointFirstMarginal]
    infer_instance
  letI : IsMarkovKernel (transportedConditionalKernel ρ z₀ D hD h) :=
    transportedConditionalKernel_isMarkovKernel ρ z₀ D hD hz₀ h
  exact conditionalKernel_eq_condExp_of_jointLaw
    (jointMeasureOnSupport ρ D h) (jointFirstMarginal ρ)
    (transportedConditionalKernel ρ z₀ D hD h)
    (jointMeasureOnSupport_eq_compProd ρ z₀ D hD hz₀ h hSupport)
    φ hφ hBound

end ProSto.Conditioning
