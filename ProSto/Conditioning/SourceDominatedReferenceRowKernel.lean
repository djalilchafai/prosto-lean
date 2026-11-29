import ProSto.Conditioning.SourceDominatedReferenceBoundedTestFunction
import ProSto.Conditioning.ConditionalKernelConditionalExpectation
import ProSto.Conditioning.ConditionalKernelOriginalSpace
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Source occurrences `ch-conditionnement.tex:claim-835-138/139`, lines
835–867. Assemble the normalized rows as a measurable probability kernel and
prove the joint-law disintegration needed to invoke the bounded-kernel
conditional-expectation theorem. -/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

/-- Replace rows with zero or infinite marginal density by a fixed point mass,
so that every row is a probability measure. -/
noncomputable def sourceDominatedReferenceMarkovRow
    (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ) : Measure ℝ :=
  if h : 0 < sourceDominatedReferenceSecondMarginal volume f y ∧
      sourceDominatedReferenceSecondMarginal volume f y < ∞ then
    sourceDominatedReferenceConditionalRow volume f y
  else Measure.dirac 0

/-- The normalized source rows with the null exceptional rows totalized to a
probability kernel. -/
noncomputable def sourceDominatedReferenceMarkovKernel
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) : Kernel ℝ ℝ where
  toFun := sourceDominatedReferenceMarkovRow f
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    let q := sourceDominatedReferenceSecondMarginal volume f
    have hq : Measurable q := sourceDominatedReferenceSecondMarginal_measurable
      volume f hf
    have hGood : MeasurableSet {y : ℝ | 0 < q y ∧ q y < ∞} := by
      exact (measurableSet_lt measurable_const hq).inter
        (measurableSet_lt hq measurable_const)
    have hRow := sourceDominatedReferenceConditionalRow_apply_measurable
      volume f hf A hA
    have hEval : (fun y => sourceDominatedReferenceMarkovRow f y A) =
        (fun y => if 0 < q y ∧ q y < ∞ then
          sourceDominatedReferenceConditionalRow volume f y A else Measure.dirac 0 A) := by
      funext y
      by_cases h : 0 < q y ∧ q y < ∞ <;>
        simp [sourceDominatedReferenceMarkovRow, q, h]
    rw [hEval]
    exact hRow.ite hGood measurable_const

/-- The exceptional-row modification is a Markov kernel. -/
theorem sourceDominatedReferenceMarkovKernel_isMarkovKernel
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    IsMarkovKernel (sourceDominatedReferenceMarkovKernel f hf) := by
  refine ⟨fun y => ?_⟩
  change IsProbabilityMeasure (sourceDominatedReferenceMarkovRow f y)
  unfold sourceDominatedReferenceMarkovRow
  by_cases h : 0 < sourceDominatedReferenceSecondMarginal volume f y ∧
      sourceDominatedReferenceSecondMarginal volume f y < ∞
  · simp only [dif_pos h]
    exact sourceDominatedReferenceConditionalRow_isProbabilityMeasure
      volume f hf y h.1 h.2
  · simp only [dif_neg h]
    exact Measure.dirac.isProbabilityMeasure

/-- On every positive finite fiber the repaired kernel is exactly the
normalized density row; only the exceptional fibers use the point mass. -/
theorem sourceDominatedReferenceMarkovKernel_eq_conditionalRow
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (y : ℝ)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal volume f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal volume f y < ∞) :
    sourceDominatedReferenceMarkovKernel f hf y =
      sourceDominatedReferenceConditionalRow volume f y := by
  simp [sourceDominatedReferenceMarkovKernel, sourceDominatedReferenceMarkovRow,
    hyPos, hyFinite]

/-- The measurable row kernel is finite, uniformly bounded by probability
mass one. -/
theorem sourceDominatedReferenceMarkovKernel_isFiniteKernel
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    IsFiniteKernel (sourceDominatedReferenceMarkovKernel f hf) := by
  haveI : IsMarkovKernel (sourceDominatedReferenceMarkovKernel f hf) :=
    sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf
  refine ⟨1, ENNReal.one_lt_top, ?_⟩
  intro y
  exact ((sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf).isProbabilityMeasure y).measure_univ.le

/-- The real-valued joint density, after swapping coordinates, is the
composition product of its marginal and the exceptional-row-modified kernel.
The rectangle equality is precisely the Tonelli ratio identity. -/
theorem sourceDominatedReference_swappedLaw_eq_compProd
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    Measure.map Prod.swap ((volume.prod volume).withDensity f) =
      (volume.withDensity (sourceDominatedReferenceSecondMarginal volume f)) ⊗ₘ
        sourceDominatedReferenceMarkovKernel f hf := by
  classical
  let ρ := (volume.prod volume).withDensity f
  let q := sourceDominatedReferenceSecondMarginal volume f
  let K := sourceDominatedReferenceMarkovKernel f hf
  have hq : Measurable q := sourceDominatedReferenceSecondMarginal_measurable
    volume f hf
  have hK : IsMarkovKernel K := sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf
  letI : IsMarkovKernel K := hK
  letI : IsFiniteKernel K := sourceDominatedReferenceMarkovKernel_isFiniteKernel f hf
  letI : SFinite (volume.withDensity q) := inferInstance
  letI : IsProbabilityMeasure (volume.withDensity q) :=
    sourceDominatedReferenceMarginal_isProbabilityMeasure volume volume f hf
  have hRect : ∀ (B A : Set ℝ), MeasurableSet B → MeasurableSet A →
      (Measure.map Prod.swap ρ) (B ×ˢ A) =
        ((volume.withDensity q) ⊗ₘ K) (B ×ˢ A) := by
    intro B A hB hA
    rw [Measure.map_apply measurable_swap (hB.prod hA)]
    have hPre : Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by
      ext z
      rcases z with ⟨x, y⟩
      simp [and_comm]
    rw [hPre]
    rw [Measure.compProd_apply_prod hB hA]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hq
      (K.measurable_coe hA) hB]
    rw [sourceDominatedReference_rectangle_disintegration
      volume volume f hf A hA B hB]
    have hFinite := sourceDominatedReferenceSecondMarginal_lt_top_ae
      volume volume f hf
    apply setLIntegral_congr_fun_ae hB
    filter_upwards [hFinite] with y hyFinite hy
    by_cases hGood : 0 < q y ∧ q y < ∞
    · have hGood' : 0 < sourceDominatedReferenceSecondMarginal volume f y ∧
          sourceDominatedReferenceSecondMarginal volume f y < ∞ := by
        simpa [q] using hGood
      simp [q, K, sourceDominatedReferenceMarkovKernel,
        sourceDominatedReferenceMarkovRow, hGood']
    · have hZero : q y = 0 := by
        by_contra hne
        have hPos : 0 < q y := pos_iff_ne_zero.mpr hne
        exact hGood ⟨hPos, hyFinite⟩
      have hZero' : sourceDominatedReferenceSecondMarginal volume f y = 0 := by
        simpa [q] using hZero
      have hRowZero : sourceDominatedReferenceConditionalRow volume f y = 0 := by
        rw [sourceDominatedReferenceConditionalRow]
        simp [sourceDominatedReferenceConditionalRowDensity, hZero']
      have hLeft : sourceDominatedReferenceSecondMarginal volume f y *
          sourceDominatedReferenceConditionalRow volume f y A = 0 := by
        rw [hZero']
        simp
      have hRight : q y * K y A = 0 := by
        rw [hZero]
        simp
      rw [hLeft]
      simpa using hRight.symm
  have hUniv : (Measure.map Prod.swap ρ) Set.univ =
      ((volume.withDensity q) ⊗ₘ K) Set.univ := by
    simpa using hRect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  have hBasic : ∀ s ∈ image2 (· ×ˢ ·)
      {B : Set ℝ | MeasurableSet B} {A : Set ℝ | MeasurableSet A},
      (Measure.map Prod.swap ρ) s = ((volume.withDensity q) ⊗ₘ K) s := by
    intro s hs
    rcases Set.mem_image2.mp hs with ⟨B, hB, A, hA, rfl⟩
    exact hRect B A hB hA
  haveI : IsFiniteMeasure (Measure.map Prod.swap ρ) := by
    refine ⟨?_⟩
    rw [hUniv]
    rw [Measure.compProd_apply_univ]
    exact measure_lt_top _ _
  exact MeasureTheory.ext_of_generate_finite (image2 (· ×ˢ ·)
      {B : Set ℝ | MeasurableSet B} {A : Set ℝ | MeasurableSet A})
    generateFrom_prod.symm isPiSystem_prod hBasic hUniv

/-- For bounded Borel `φ`, the normalized row expectation is the conditional
expectation of the second coordinate given the first coordinate under the
swapped joint density law. -/
theorem sourceDominatedReference_boundedTest_condExp
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (Measure.map Prod.swap ((volume.prod volume).withDensity f))[
      (fun p : ℝ × ℝ => φ p.2) | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[
        Measure.map Prod.swap ((volume.prod volume).withDensity f)]
      fun p => ∫ x, φ x ∂sourceDominatedReferenceMarkovKernel f hf p.1 := by
  let ρ := Measure.map Prod.swap ((volume.prod volume).withDensity f)
  let ν := volume.withDensity (sourceDominatedReferenceSecondMarginal volume f)
  let K := sourceDominatedReferenceMarkovKernel f hf
  have hρ : IsProbabilityMeasure ρ := by
    dsimp [ρ]
    infer_instance
  letI : IsProbabilityMeasure ρ := hρ
  have hν : IsProbabilityMeasure ν :=
    sourceDominatedReferenceMarginal_isProbabilityMeasure volume volume f hf
  letI : IsProbabilityMeasure ν := hν
  have hK : IsMarkovKernel K := sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf
  letI : IsMarkovKernel K := hK
  exact conditionalKernel_eq_condExp_of_jointLaw ρ ν K
    (sourceDominatedReference_swappedLaw_eq_compProd f hf) φ hφ hBound

/-- The kernel integral in the conditional-expectation theorem is exactly the
source density ratio almost everywhere under the marginal law. -/
theorem sourceDominatedReferenceMarkovKernel_testIntegral_eq_ratio_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    ∀ᵐ y ∂volume.withDensity
        (sourceDominatedReferenceSecondMarginal volume f),
      ∫ x, φ x ∂sourceDominatedReferenceMarkovKernel f hf y =
        sourceDominatedReferenceTestRatio volume f φ y := by
  let q := sourceDominatedReferenceSecondMarginal volume f
  have hq : Measurable q := sourceDominatedReferenceSecondMarginal_measurable volume f hf
  have hPos := sourceDominatedReferenceMarginal_pos_ae volume volume f hf
  have hFiniteRef := sourceDominatedReferenceSecondMarginal_lt_top_ae volume volume f hf
  have hFinite : ∀ᵐ y ∂volume.withDensity q, q y < ∞ := by
    rw [ae_withDensity_iff hq]
    filter_upwards [hFiniteRef] with y hy _
    exact hy
  filter_upwards [hPos, hFinite] with y hyPos hyFinite
  obtain ⟨C, hC⟩ := hBound
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (φ 0)) (hC 0)
  have hprob : IsProbabilityMeasure (sourceDominatedReferenceConditionalRow volume f y) :=
    sourceDominatedReferenceConditionalRow_isProbabilityMeasure volume f hf y hyPos hyFinite
  have hRow : Integrable φ (sourceDominatedReferenceConditionalRow volume f y) := by
    apply Integrable.of_bound hφ.stronglyMeasurable.aestronglyMeasurable C
    exact Filter.Eventually.of_forall hC
  have hRatio := sourceDominatedReference_row_integral_eq_ratio
    volume f hf φ hφ y hyPos hyFinite hRow
  have hGood : 0 < sourceDominatedReferenceSecondMarginal volume f y ∧
      sourceDominatedReferenceSecondMarginal volume f y < ∞ := ⟨hyPos, hyFinite⟩
  simpa [sourceDominatedReferenceMarkovKernel, sourceDominatedReferenceMarkovRow, hGood]
    using hRatio

/-- Full bounded-Borel conditional-density identity on the swapped joint law:
the conditional expectation given the first coordinate equals the explicit
row ratio evaluated at that coordinate. -/
theorem sourceDominatedReference_boundedTest_ratio_condExp
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (Measure.map Prod.swap ((volume.prod volume).withDensity f))[
      (fun p : ℝ × ℝ => φ p.2) | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[
        Measure.map Prod.swap ((volume.prod volume).withDensity f)]
      fun p => sourceDominatedReferenceTestRatio volume f φ p.1 := by
  let ρ := Measure.map Prod.swap ((volume.prod volume).withDensity f)
  let ν := volume.withDensity (sourceDominatedReferenceSecondMarginal volume f)
  let K := sourceDominatedReferenceMarkovKernel f hf
  haveI : IsProbabilityMeasure ρ := by
    dsimp [ρ]
    infer_instance
  haveI : IsProbabilityMeasure ν :=
    sourceDominatedReferenceMarginal_isProbabilityMeasure volume volume f hf
  haveI : IsMarkovKernel K := sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf
  have hJoint : ρ = ν ⊗ₘ K := by
    exact sourceDominatedReference_swappedLaw_eq_compProd f hf
  have hCond := sourceDominatedReference_boundedTest_condExp f hf φ hφ hBound
  have hRow := sourceDominatedReferenceMarkovKernel_testIntegral_eq_ratio_ae
    f hf φ hφ hBound
  have hMeasIntegral : Measurable (fun y => ∫ x, φ x ∂K y) :=
    hφ.stronglyMeasurable.integral_kernel.measurable
  have hMeasRatio : Measurable (sourceDominatedReferenceTestRatio volume f φ) :=
    sourceDominatedReferenceTestRatio_measurable f hf φ hφ
  have hLift : (fun p : ℝ × ℝ => ∫ x, φ x ∂K p.1) =ᵐ[ν ⊗ₘ K]
      fun p => sourceDominatedReferenceTestRatio volume f φ p.1 :=
    Measure.ae_compProd_of_ae_fst K
      (measurableSet_eq_fun hMeasIntegral hMeasRatio) hRow
  have hLift' : (fun p : ℝ × ℝ => ∫ x, φ x ∂K p.1) =ᵐ[ρ]
      fun p => sourceDominatedReferenceTestRatio volume f φ p.1 := by
    simpa [ρ, ν, hJoint] using hLift
  exact hCond.trans hLift'

/-- Source-space form of the bounded conditional-density identity. If the
joint law of `(X,Y)` has density `f`, then the explicit row ratio evaluated at
`Y` is a version of `E[φ(X) | σ(Y)]`. -/
theorem sourceDominatedReference_boundedTest_ratio_condExp_of_pair
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hPair : P.map (fun ω => (X ω, Y ω)) = (volume.prod volume).withDensity f)
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (fun ω => sourceDominatedReferenceTestRatio volume f φ (Y ω)) =ᵐ[P]
      P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y (borel ℝ)] := by
  let pair : Ω → ℝ × ℝ := fun ω => (X ω, Y ω)
  let ρ := (volume.prod volume).withDensity f
  let ν := volume.withDensity (sourceDominatedReferenceSecondMarginal volume f)
  let K := sourceDominatedReferenceMarkovKernel f hf
  have hPairMeas : Measurable pair := hX.prodMk hY
  have hSwap : P.map (fun ω => (Y ω, X ω)) = Measure.map Prod.swap ρ := by
    calc
      P.map (fun ω => (Y ω, X ω)) = P.map (Prod.swap ∘ pair) := by
        congr 1
      _ = (P.map pair).map Prod.swap := by
        exact (Measure.map_map measurable_swap hPairMeas).symm
      _ = Measure.map Prod.swap ρ := by rw [hPair]
  have hMarginal : P.map Y = ν := by
    calc
      P.map Y = P.map (Prod.snd ∘ pair) := by
        congr 1
      _ = (P.map pair).map Prod.snd := by
        exact (Measure.map_map measurable_snd hPairMeas).symm
      _ = ρ.map Prod.snd := by rw [hPair]
      _ = ν := by
        simpa [ρ, ν] using sourceDominatedReference_map_snd_eq_withDensity_marginal
          volume volume f hf
  have hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K := by
    rw [hSwap, hMarginal]
    exact sourceDominatedReference_swappedLaw_eq_compProd f hf
  have hK : IsMarkovKernel K := sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf
  letI : IsMarkovKernel K := hK
  obtain ⟨C, hC⟩ := hBound
  have hInt : Integrable (fun ω => φ (X ω)) P := by
    apply Integrable.of_bound (hφ.stronglyMeasurable.comp_measurable hX).aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun ω => hC (X ω)
  have hKernel := conditionalKernel_original_integrable_mean
    P X Y hX hY K hJoint φ hφ.stronglyMeasurable hInt
  have hKernelRatio : (fun y => ∫ x, φ x ∂K y) =ᵐ[P.map Y]
      sourceDominatedReferenceTestRatio volume f φ := by
    rw [hMarginal]
    exact sourceDominatedReferenceMarkovKernel_testIntegral_eq_ratio_ae
      f hf φ hφ ⟨C, hC⟩
  have hLift := ae_of_ae_map hY.aemeasurable hKernelRatio
  have hLift' : (fun ω => ∫ x, φ x ∂K (Y ω)) =ᵐ[P]
      fun ω => sourceDominatedReferenceTestRatio volume f φ (Y ω) := hLift
  exact hLift'.symm.trans hKernel.2.symm

/-- Indicator tests specialize the bounded-observable formula to the source
conditional-probability transfer identity. On every positive finite fiber,
the conditional event ratio is exactly `K_y(A)`. -/
theorem sourceDominatedReference_conditionalEvent_eq_kernel
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (A : Set ℝ) (hA : MeasurableSet A) (y : ℝ)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal volume f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal volume f y < ∞) :
    sourceDominatedReferenceMarkovKernel f hf y A =
      ENNReal.ofReal (sourceDominatedReferenceTestRatio volume f
        (A.indicator (fun _ : ℝ => (1 : ℝ))) y) := by
  let φ : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator hA
  have hφBound : ∀ x, ‖φ x‖ ≤ (1 : ℝ) := by
    intro x
    by_cases hx : x ∈ A <;> simp [φ, hx]
  have hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C := ⟨1, hφBound⟩
  have hprob : IsProbabilityMeasure (sourceDominatedReferenceConditionalRow volume f y) :=
    sourceDominatedReferenceConditionalRow_isProbabilityMeasure volume f hf y hyPos hyFinite
  have hRowInt : Integrable φ (sourceDominatedReferenceConditionalRow volume f y) := by
    apply Integrable.of_bound hφ.stronglyMeasurable.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall hφBound
  have hRatio := sourceDominatedReference_row_integral_eq_ratio
    volume f hf φ hφ y hyPos hyFinite hRowInt
  have hGood : 0 < sourceDominatedReferenceSecondMarginal volume f y ∧
      sourceDominatedReferenceSecondMarginal volume f y < ∞ := ⟨hyPos, hyFinite⟩
  have hKrow : sourceDominatedReferenceMarkovKernel f hf y =
      sourceDominatedReferenceConditionalRow volume f y := by
    simp [sourceDominatedReferenceMarkovKernel,
      sourceDominatedReferenceMarkovRow, hGood]
  haveI : IsMarkovKernel (sourceDominatedReferenceMarkovKernel f hf) :=
    sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf
  have hfiniteA : sourceDominatedReferenceMarkovKernel f hf y A < ∞ :=
    measure_lt_top _ _
  calc
    sourceDominatedReferenceMarkovKernel f hf y A =
        ENNReal.ofReal ((sourceDominatedReferenceMarkovKernel f hf y A).toReal) :=
          (ENNReal.ofReal_toReal hfiniteA.ne).symm
    _ = ENNReal.ofReal (∫ x, φ x ∂sourceDominatedReferenceMarkovKernel f hf y) := by
      congr 1
      rw [integral_indicator_const (1 : ℝ) hA]
      simp [Measure.real]
    _ = ENNReal.ofReal (∫ x, φ x ∂sourceDominatedReferenceConditionalRow volume f y) := by
      rw [hKrow]
    _ = ENNReal.ofReal (sourceDominatedReferenceTestRatio volume f φ y) :=
      congrArg ENNReal.ofReal hRatio

end ProSto.Conditioning
