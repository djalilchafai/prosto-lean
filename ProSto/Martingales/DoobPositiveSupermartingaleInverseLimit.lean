import ProSto.Martingales.DoobPositiveSupermartingaleProcessLimit
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Inverting the limiting transform in `doobsurmartpos`

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1805–1817.
This module derives the limit of `Y` from the already formalized Doob
decomposition argument, then applies the inverse of a bijection from
`[0,∞)` onto `(0,1]`. Strict decrease and the two inverse identities derive
continuity on the range and divergence at zero; neither property is assumed
as a limit statement about the process `Y`.

The expectation/Fatou conclusion for `X` is a subsequent step and is not
claimed here.
-/

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProSto.Martingales

/-- The source codomain for the transform `f : [0,∞) → (0,1]`. -/
abbrev DoobPositiveTransformRange := {y : ℝ // y ∈ Set.Ioc (0 : ℝ) 1}

/-- Regard the source transform as a map into its stated range. -/
noncomputable def doobPositiveTransformReal
    (f : ℝ≥0 ≃ DoobPositiveTransformRange) (x : ℝ) : ℝ :=
  (f x.toNNReal).val

/-- Extend the inverse of the source bijection to the real line; only values
in `(0,1]` are used in the proof. -/
noncomputable def doobPositiveInverseReal
    (f : ℝ≥0 ≃ DoobPositiveTransformRange) (y : ℝ) : ℝ :=
  if hy : 0 < y ∧ y ≤ 1 then
    (f.symm ⟨y, by simpa [Set.mem_Ioc] using hy⟩ : ℝ)
  else 0

/-- The transform of the source bijection is strictly decreasing on the
nonnegative real line. -/
theorem doobPositiveTransformReal_strictAnti
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hf : StrictAnti (fun x : ℝ≥0 => (f x).val)) :
    StrictAntiOn (doobPositiveTransformReal f) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hxt : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx
  have hyt : (y.toNNReal : ℝ) = y := Real.coe_toNNReal y hy
  have hxyNN : x.toNNReal < y.toNNReal := by
    exact_mod_cast (show (x.toNNReal : ℝ) < (y.toNNReal : ℝ) by simpa [hxt, hyt] using hxy)
  simpa [doobPositiveTransformReal] using hf hxyNN

/-- On its source range, the inverse bijection is nonnegative and satisfies
both inverse identities. These facts are derived from the `Equiv`, rather
than supplied as separate assumptions. -/
theorem doobPositiveInverseReal_contracts
    (f : ℝ≥0 ≃ DoobPositiveTransformRange) :
    (∀ y, 0 < y → y ≤ 1 → 0 ≤ doobPositiveInverseReal f y) ∧
    (∀ y, 0 < y → y ≤ 1 →
      doobPositiveTransformReal f (doobPositiveInverseReal f y) = y) ∧
    (∀ x, 0 ≤ x → doobPositiveInverseReal f (doobPositiveTransformReal f x) = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy0 hy1
    simp [doobPositiveInverseReal, hy0, hy1]
  · intro y hy0 hy1
    let hy : DoobPositiveTransformRange := ⟨y, by simpa [Set.mem_Ioc] using And.intro hy0 hy1⟩
    have hcoe : ((f.symm hy : ℝ≥0) : ℝ) ≥ 0 := (f.symm hy).property
    have htoNN : (doobPositiveInverseReal f y).toNNReal = f.symm hy := by
      apply NNReal.coe_injective
      have hcond : 0 < y ∧ y ≤ 1 := ⟨hy0, hy1⟩
      rw [doobPositiveInverseReal, dite_eq_left hcond]
      rw [Real.coe_toNNReal _ hcoe]
    change (f (doobPositiveInverseReal f y).toNNReal).val = y
    rw [htoNN]
    exact congrArg Subtype.val (Equiv.apply_symm_apply f hy)
  · intro x hx
    have hxNN : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx
    have hval := (f x.toNNReal).property
    have hval' : (f x.toNNReal).val ∈ Set.Ioc (0 : ℝ) 1 := hval
    have hcond : 0 < (f x.toNNReal).val ∧ (f x.toNNReal).val ≤ 1 :=
      Set.mem_Ioc.mp hval
    change doobPositiveInverseReal f (f x.toNNReal).val = x
    rw [doobPositiveInverseReal, dite_eq_left hcond]
    change ((f.symm ⟨(f x.toNNReal).val, hval'⟩ : ℝ≥0) : ℝ) = x
    simp [Equiv.symm_apply_apply, hxNN]

/-- The source convention for the inverse at zero: `f⁻¹(0)=+∞`. -/
noncomputable def doobPositiveXInfinity
    {Ω : Type*} (Ylim : Ω → ℝ) (g : ℝ → ℝ) : Ω → ℝ≥0∞ :=
  fun ω => if Ylim ω = 0 then ∞ else ENNReal.ofReal (g (Ylim ω))

/-- A strictly decreasing source transform has an inverse that diverges at
zero. This is the endpoint property needed for the `Y∞=0` branch. -/
theorem tendsto_inverse_at_zero_of_strictAnti
    (f g : ℝ → ℝ)
    (hStrictAnti : StrictAntiOn f (Set.Ici (0 : ℝ)))
    (hFpositive : ∀ x, 0 ≤ x → 0 < f x)
    (hFleOne : ∀ x, 0 ≤ x → f x ≤ 1)
    (hGnonneg : ∀ y, 0 < y → y ≤ 1 → 0 ≤ g y)
    (hInvRight : ∀ y, 0 < y → y ≤ 1 → f (g y) = y) :
    Tendsto g (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let c : ℝ := max b 0 + 1
  have hb : b < c := by dsimp [c]; linarith [le_max_left b 0]
  have hc : 0 < c := by dsimp [c]; linarith [le_max_right b 0]
  have hfcPos := hFpositive c (le_of_lt hc)
  have hfcLe := hFleOne c (le_of_lt hc)
  have hSmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), y < f c := by
    have hAt : ∀ᶠ y in 𝓝 (0 : ℝ), y < f c := eventually_lt_nhds hfcPos
    exact hAt.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hSmall] with y hy hSmallY
  have hyLeOne : y ≤ 1 := le_trans (le_of_lt hSmallY) hfcLe
  by_contra hNot
  have hgyLt : g y < c := lt_trans (lt_of_not_ge hNot) hb
  have hStrict := hStrictAnti (hGnonneg y hy hyLeOne) (le_of_lt hc) hgyLt
  rw [hInvRight y hy hyLeOne] at hStrict
  exact (not_lt_of_ge hStrict.le) hSmallY

/-- The inverse of a strictly decreasing bijection is continuous on its range.
This order-topological proof only uses strict decrease and the two inverse
identities; it does not assume a separate continuity theorem for `g`. -/
theorem continuousWithinAt_inverse_of_strictAnti
    (f g : ℝ → ℝ)
    (hStrictAnti : StrictAntiOn f (Set.Ici (0 : ℝ)))
    (hGnonneg : ∀ y, 0 < y → y ≤ 1 → 0 ≤ g y)
    (hInvRight : ∀ y, 0 < y → y ≤ 1 → f (g y) = y)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt g (Set.Ioc (0 : ℝ) 1) y := by
  have hyPos : 0 < y := hy.1
  have hyLe : y ≤ 1 := hy.2
  have hgyNonneg := hGnonneg y hyPos hyLe
  have hDomain : ∀ᶠ z in 𝓝[Set.Ioc (0 : ℝ) 1] y, z ∈ Set.Ioc (0 : ℝ) 1 :=
    self_mem_nhdsWithin
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    by_cases haNeg : a < 0
    · filter_upwards [hDomain] with z hz
      exact lt_of_lt_of_le haNeg (hGnonneg z hz.1 hz.2)
    · have haNonneg : 0 ≤ a := le_of_not_gt haNeg
      have hfa : y < f a := by
        rw [← hInvRight y hyPos hyLe]
        exact hStrictAnti haNonneg hgyNonneg ha
      have hSmall : ∀ᶠ z in 𝓝[Set.Ioc (0 : ℝ) 1] y, z < f a :=
        (eventually_lt_nhds hfa).filter_mono nhdsWithin_le_nhds
      filter_upwards [hDomain, hSmall] with z hz hzSmall
      by_contra hNot
      have hgzLe : g z ≤ a := le_of_not_gt hNot
      have hOrder : f a ≤ f (g z) := by
        rcases eq_or_lt_of_le hgzLe with hEq | hLt
        · rw [hEq]
        · exact le_of_lt (hStrictAnti (hGnonneg z hz.1 hz.2) haNonneg hLt)
      rw [hInvRight z hz.1 hz.2] at hOrder
      exact (not_le_of_gt hzSmall) hOrder
  · intro b hb
    have hbNonneg : 0 ≤ b := le_trans hgyNonneg (le_of_lt hb)
    have hfb : f b < y := by
      rw [← hInvRight y hyPos hyLe]
      exact hStrictAnti hgyNonneg hbNonneg hb
    have hLarge : ∀ᶠ z in 𝓝[Set.Ioc (0 : ℝ) 1] y, f b < z :=
      (eventually_gt_nhds hfb).filter_mono nhdsWithin_le_nhds
    filter_upwards [hDomain, hLarge] with z hz hzLarge
    by_contra hNot
    have hbLe : b ≤ g z := le_of_not_gt hNot
    have hOrder : f (g z) ≤ f b := by
      rcases eq_or_lt_of_le hbLe with hEq | hLt
      · rw [hEq]
      · exact le_of_lt (hStrictAnti hbNonneg (hGnonneg z hz.1 hz.2) hLt)
    rw [hInvRight z hz.1 hz.2] at hOrder
    exact (not_le_of_gt hzLarge) hOrder

/-- Once the limit of `Y` is supplied, a continuous inverse on `(0,1]` and an
inverse diverging at zero give the source's extended-real convergence of
`X=f⁻¹(Y)`. The endpoint-divergence property is stated for the inverse map;
it is the elementary inverse-function consequence of strict decrease and
surjectivity of the source `f` and is isolated here for API reuse. -/
theorem doobPositive_inverse_transform_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Y : ℕ → Ω → ℝ) (Ylim : Ω → ℝ) (g : ℝ → ℝ)
    (hYpositive : ∀ n ω, 0 < Y n ω)
    (hYupper : ∀ n ω, Y n ω ≤ 1)
    (hYPath : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Ylim ω)))
    (hYlimRange : ∀ᵐ ω ∂μ, Ylim ω ∈ Set.Icc 0 1)
    (hInvContinuous : ∀ y, y ∈ Set.Ioc (0 : ℝ) 1 →
      ContinuousWithinAt g (Set.Ioc (0 : ℝ) 1) y)
    (hInvDivergesAtZero : Tendsto g (𝓝[>] (0 : ℝ)) atTop) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => ENNReal.ofReal (g (Y n ω))) atTop
        (𝓝 (doobPositiveXInfinity Ylim g ω)) := by
  filter_upwards [hYPath, hYlimRange] with ω hPath hRange
  rcases hRange with ⟨hNonneg, hLeOne⟩
  by_cases hZero : Ylim ω = 0
  · have hYlimZero : Ylim ω = 0 := hZero
    have hPathWithin : Tendsto (fun n => Y n ω) atTop
        (𝓝[>] (0 : ℝ)) := by
      have hPathZero : Tendsto (fun n => Y n ω) atTop (𝓝 (0 : ℝ)) := by
        simpa [hZero] using hPath
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hPathZero, Filter.Eventually.of_forall (hYpositive · ω)⟩
    have hInvPath : Tendsto (fun n => g (Y n ω)) atTop atTop :=
      hInvDivergesAtZero.comp hPathWithin
    have hENN : Tendsto ENNReal.ofReal atTop (𝓝 (∞ : ℝ≥0∞)) :=
      ENNReal.tendsto_ofReal_atTop
    have hComposed : Tendsto
        (fun n => ENNReal.ofReal (g (Y n ω))) atTop (𝓝 (∞ : ℝ≥0∞)) := by
      change Tendsto (ENNReal.ofReal ∘ fun n => g (Y n ω)) atTop (𝓝 ∞)
      exact hENN.comp hInvPath
    simpa [doobPositiveXInfinity, hYlimZero] using hComposed
  · have hPositive : 0 < Ylim ω := lt_of_le_of_ne hNonneg (Ne.symm hZero)
    have hPathWithin : Tendsto (fun n => Y n ω) atTop
        (𝓝[Set.Ioc (0 : ℝ) 1] (Ylim ω)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hPath, Filter.Eventually.of_forall fun n =>
        ⟨hYpositive n ω, hYupper n ω⟩⟩
    have hInvPath : Tendsto (fun n => g (Y n ω)) atTop
        (𝓝 (g (Ylim ω))) :=
      (hInvContinuous (Ylim ω) ⟨hPositive, hLeOne⟩).tendsto.comp hPathWithin
    have hOfReal : ContinuousAt ENNReal.ofReal (g (Ylim ω)) :=
      ENNReal.continuous_ofReal.continuousAt
    have hENNPath : Tendsto (fun n => ENNReal.ofReal (g (Y n ω))) atTop
        (𝓝 (ENNReal.ofReal (g (Ylim ω)))) :=
      hOfReal.tendsto.comp hInvPath
    simpa [doobPositiveXInfinity, hZero] using hENNPath

/-- The source's `X` convergence after deriving `Y∞` from the Doob
decomposition. The source transform is represented as a bijection
`ℝ≥0 ≃ (0,1]`; the inverse identities are derived from that `Equiv`. The
Doob decomposition and the pointwise source relation `Y=f(X)` remain explicit
inputs. -/
theorem doobPositiveSupermartingale_inverse_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X Y M A : ℕ → Ω → ℝ)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hFStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hM : Martingale M ℱ μ)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hAadapted : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)))
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYadapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ k ω, A k ω ≤ A (k + 1) ω)
    (hYrange : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ 1)
    (hYeqfX : ∀ n ω,
      Y n ω = doobPositiveTransformReal f (X n ω))
    (hXnonneg : ∀ n ω, 0 ≤ X n ω)
    :
    ∃ Mlim : Lp ℝ 2 μ,
      ∀ᵐ ω ∂μ,
        Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop
          (𝓝 (doobPositiveXInfinity (doobPositiveYInfinity Y A Mlim)
            (doobPositiveInverseReal f) ω)) := by
  obtain ⟨Mlim, hYConverges⟩ :=
    doobPositiveSupermartingale_process_converges ℱ Y M A hM hM0
      hAadapted hDecomp hYadapted hA0 hAmono hYrange
  have hYPath : ∀ᵐ ω ∂μ,
      Tendsto (fun n => Y n ω) atTop
        (𝓝 (doobPositiveYInfinity Y A Mlim ω)) :=
    hYConverges.mono fun ω hω => hω.1
  have hYlimitRange : ∀ᵐ ω ∂μ,
      doobPositiveYInfinity Y A Mlim ω ∈ Set.Icc 0 1 :=
    hYConverges.mono fun ω hω => ⟨hω.2.1, hω.2.2⟩
  have hYpositive : ∀ n ω, 0 < Y n ω := by
    intro n ω
    rw [hYeqfX n ω]
    exact (f (X n ω).toNNReal).property.1
  let g : ℝ → ℝ := doobPositiveInverseReal f
  have hInvContracts := doobPositiveInverseReal_contracts f
  have hInvNonneg : ∀ y, 0 < y → y ≤ 1 → 0 ≤ g y := hInvContracts.1
  have hInvRight : ∀ y, 0 < y → y ≤ 1 →
      doobPositiveTransformReal f (g y) = y := hInvContracts.2.1
  have hInvLeft : ∀ x, 0 ≤ x → g (doobPositiveTransformReal f x) = x :=
    hInvContracts.2.2
  have hStrictAnti := doobPositiveTransformReal_strictAnti f hFStrict
  have hFpositive : ∀ x, 0 ≤ x → 0 < doobPositiveTransformReal f x := by
    intro x hx
    exact (f x.toNNReal).property.1
  have hFleOne : ∀ x, 0 ≤ x → doobPositiveTransformReal f x ≤ 1 := by
    intro x hx
    exact (f x.toNNReal).property.2
  have hInvDivergesAtZero := tendsto_inverse_at_zero_of_strictAnti
    (doobPositiveTransformReal f) g hStrictAnti hFpositive hFleOne hInvNonneg hInvRight
  have hInvContinuous : ∀ y, y ∈ Set.Ioc (0 : ℝ) 1 →
      ContinuousWithinAt g (Set.Ioc (0 : ℝ) 1) y := by
    intro y hy
    exact continuousWithinAt_inverse_of_strictAnti
      (doobPositiveTransformReal f) g hStrictAnti
      hInvNonneg hInvRight hy
  have hXTendsto := doobPositive_inverse_transform_tendsto Y
    (doobPositiveYInfinity Y A Mlim) g hYpositive
    (fun n ω => (hYrange n ω).2) hYPath hYlimitRange
    hInvContinuous hInvDivergesAtZero
  refine ⟨Mlim, ?_⟩
  filter_upwards [hXTendsto] with ω hω
  have hEq : (fun n => ENNReal.ofReal (X n ω)) =
      fun n => ENNReal.ofReal (g (Y n ω)) := by
    funext n
    rw [hYeqfX n ω, hInvLeft (X n ω) (hXnonneg n ω)]
  simpa [hEq] using hω

end ProSto.Martingales
