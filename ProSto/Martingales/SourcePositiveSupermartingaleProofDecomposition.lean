import ProSto.Martingales.DoobPositiveExponentialTransform
import ProSto.Martingales.DoobPositiveSupermartingaleStoppedMartingale
import ProSto.Martingales.DoobSubmartingaleCompensatorMCT

/-!
# Proof of `doobsurmartpos`: transform, Doob decomposition, truncation

Source: `ch-martingales.tex`, proof of theorem `doobsurmartpos`,
lines 1732–1767.

`f : [0,∞) → (0,1]` convex, strictly decreasing bijection is modelled by
`f : ℝ≥0 ≃ DoobPositiveTransformRange` (`DoobPositiveTransformRange = (0,1]`)
with `StrictAnti` and convexity of its real extension on `[0,∞)`.
`Y = f(X)`, and `M`, `A` are the *canonical* Doob decomposition
(`doobExistenceMartingalePart`, `doobExistencePredictablePart`) of `Y`.
The truncation time `T_R = inf {n ≥ 0 : A_{n+1} > R}` is
`doobPositiveDriftTruncationTime A R`.
-/

open Filter MeasureTheory
open scoped Topology ProbabilityTheory ENNReal NNReal

namespace ProSto.Martingales

/-! ### Lines 1732–1737: the transform -/

/-- `x ↦ 1/(1+x)` as a bijection `[0,∞) → (0,1]`. -/
noncomputable def doobPositiveInvOnePlusEquiv : ℝ≥0 ≃ DoobPositiveTransformRange where
  toFun x := ⟨1 / (1 + (x : ℝ)), by positivity,
    (div_le_one (by positivity)).mpr (by linarith [x.2])⟩
  invFun y := ⟨1 / y.val - 1, by
    have h1 := y.2.1; have h2 := y.2.2
    rw [sub_nonneg, le_div_iff₀ h1]; linarith⟩
  left_inv x := by
    apply NNReal.coe_injective
    change 1 / (1 / (1 + (x : ℝ))) - 1 = (x : ℝ)
    rw [one_div_one_div]; ring
  right_inv y := by
    apply Subtype.ext
    change 1 / (1 + (1 / y.val - 1)) = y.val
    rw [show 1 + (1 / y.val - 1) = 1 / y.val by ring, one_div_one_div]

theorem doobPositiveInvOnePlusEquiv_apply (x : ℝ) (hx : 0 ≤ x) :
    doobPositiveTransformReal doobPositiveInvOnePlusEquiv x = 1 / (1 + x) := by
  change 1 / (1 + ((x.toNNReal : ℝ≥0) : ℝ)) = 1 / (1 + x)
  rw [Real.coe_toNNReal _ hx]

theorem doobPositiveInvOnePlusEquiv_strictAnti :
    StrictAnti (fun x : ℝ≥0 => (doobPositiveInvOnePlusEquiv x).val) := by
  intro x y h
  change 1 / (1 + (y : ℝ)) < 1 / (1 + (x : ℝ))
  have hx : (0 : ℝ) < 1 + x := by positivity
  exact one_div_lt_one_div_of_lt hx (by linarith [show (x : ℝ) < y from h])

theorem doobPositiveInvOnePlusEquiv_convex :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal doobPositiveInvOnePlusEquiv) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  have hxy : 0 ≤ a • x + b • y := add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
  rw [doobPositiveInvOnePlusEquiv_apply _ hxy, doobPositiveInvOnePlusEquiv_apply _ hx',
    doobPositiveInvOnePlusEquiv_apply _ hy']
  have h := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (show (1 + x : ℝ) ∈ Set.Ioi 0 by
    simp only [Set.mem_Ioi]; linarith) (show (1 + y : ℝ) ∈ Set.Ioi 0 by
    simp only [Set.mem_Ioi]; linarith) ha hb hab
  simp only [zpow_neg, zpow_one, smul_eq_mul] at h ⊢
  have he : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
    linear_combination hab
  rw [he] at h
  simpa [one_div] using h

/-- Lines 1732–1737.  For an admissible `f` (convex, strictly decreasing
bijection `[0,∞) → (0,1]`), `Y = f(X)` is a submartingale with values in
`(0,1] ⊆ [0,1]`; `f(x) = e^{-x}` and `f(x) = 1/(1+x)` are admissible. -/
theorem source_psm_transform
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    Submartingale Y ℱ μ ∧ (∀ n ω, 0 < Y n ω ∧ Y n ω ≤ 1) ∧
      (StrictAnti (fun x : ℝ≥0 => (doobPositiveExpEquiv x).val) ∧
        ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal doobPositiveExpEquiv) ∧
        ∀ x : ℝ, 0 ≤ x → doobPositiveTransformReal doobPositiveExpEquiv x = Real.exp (-x)) ∧
      (StrictAnti (fun x : ℝ≥0 => (doobPositiveInvOnePlusEquiv x).val) ∧
        ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal doobPositiveInvOnePlusEquiv) ∧
        ∀ x : ℝ, 0 ≤ x → doobPositiveTransformReal doobPositiveInvOnePlusEquiv x = 1 / (1 + x)) := by
  intro Y
  refine ⟨(doobPositiveTransform_of_positive_supermartingale ℱ X hX hXpositive f hStrict
    hConvex).1, fun n ω => doobPositiveTransform_range f (X n ω),
    ⟨doobPositiveExpEquiv_strictAnti, doobPositiveExpEquiv_convex, fun x hx => ?_⟩,
    ⟨doobPositiveInvOnePlusEquiv_strictAnti, doobPositiveInvOnePlusEquiv_convex,
      doobPositiveInvOnePlusEquiv_apply⟩⟩
  change Real.exp (-((x.toNNReal : ℝ≥0) : ℝ)) = Real.exp (-x)
  rw [Real.coe_toNNReal _ hx]

/-! ### Lines 1738–1748: Doob decomposition and the increasing part -/

/-- Lines 1738–1748.  `Y = Y₀ + M + A`, `M₀ = A₀ = 0`, `M` martingale, `A`
predictable (`A_{n+1}` is `ℱₙ`-measurable) and a.s. nondecreasing;
`E(Aₙ) = E(Yₙ - Y₀) ≤ 1`; by monotone convergence `Aₙ ↗ A∞ < ∞` a.s. and
`A∞ ∈ L¹`. -/
theorem source_psm_doob_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    let A := doobExistencePredictablePart ℱ μ Y
    let M := doobExistenceMartingalePart ℱ μ Y
    (∀ n ω, Y n ω = Y 0 ω + M n ω + A n ω) ∧ M 0 = 0 ∧ A 0 = 0 ∧
    Martingale M ℱ μ ∧ (∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => A n ω)) ∧
    (∀ n, ∫ ω, A n ω ∂μ = ∫ ω, (Y n ω - Y 0 ω) ∂μ ∧ ∫ ω, A n ω ∂μ ≤ 1) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (A n ω)) atTop
      (𝓝 (doobPositiveAInfinity A ω))) ∧
    (∀ᵐ ω ∂μ, doobPositiveAInfinity A ω < ∞) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop
      (𝓝 ((doobPositiveAInfinity A ω).toReal))) ∧
    Integrable (fun ω => (doobPositiveAInfinity A ω).toReal) μ := by
  intro Y A M
  have hT := doobPositiveTransform_of_positive_supermartingale ℱ X hX hXpositive f hStrict hConvex
  have hYsub : Submartingale Y ℱ μ := hT.1
  have hYint (n : ℕ) : Integrable (Y n) μ := hYsub.integrable n
  obtain ⟨hA0, hM0, hAint, hAadapt, hMint, _, hApred, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ Y hYint hYsub.stronglyAdapted
  have hAmono : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) := by
    filter_upwards [doobPredictableCandidate_increasing_and_nonneg_ae ℱ Y hYsub] with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω.1
  have hMexp (n : ℕ) : ∫ ω, M n ω ∂μ = 0 := by
    calc ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae (hMmart.condExp_ae_eq (Nat.zero_le n))
      _ = 0 := by simp [show M 0 = 0 from hM0]
  have hAid (n : ℕ) : ∫ ω, A n ω ∂μ = ∫ ω, (Y n ω - Y 0 ω) ∂μ := by
    have hpt : A n = fun ω => (Y n ω - Y 0 ω) - M n ω := by
      funext ω; have := hDecomp n ω; linarith
    rw [hpt]
    have h1 : Integrable (fun ω => Y n ω - Y 0 ω) μ := (hYint n).sub (hYint 0)
    have h2 : Integrable (fun ω => M n ω) μ := hMint n
    rw [integral_sub h1 h2, hMexp n, sub_zero]
  have hAle (n : ℕ) : ∫ ω, A n ω ∂μ ≤ 1 := by
    rw [hAid n]
    calc ∫ ω, (Y n ω - Y 0 ω) ∂μ ≤ ∫ ω, (1 : ℝ) ∂μ := by
          refine integral_mono ((hYint n).sub (hYint 0)) (integrable_const 1) fun ω => ?_
          have h1 := doobPositiveTransform_range f (X n ω)
          have h2 := doobPositiveTransform_range f (X 0 ω)
          change doobPositiveTransformReal f (X n ω) - doobPositiveTransformReal f (X 0 ω) ≤ 1
          linarith [h1.2, h2.1]
      _ = 1 := by simp
  obtain ⟨hAfin, hAlim, hAinfInt, _⟩ := doobCompensator_mct_integrable_limit A 1 zero_le_one
    (fun ω => congrFun hA0 ω) (fun n => ((hAadapt n).mono (ℱ.le n)).measurable)
    hAint hAmono hAle
  refine ⟨hDecomp, hM0, hA0, hMmart, hApred, hAmono, fun n => ⟨hAid n, hAle n⟩, ?_, hAfin,
    hAlim, hAinfInt⟩
  filter_upwards [hAmono] with ω hω
  have hm : Monotone fun n => ENNReal.ofReal (A n ω) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (hω hij)
  simpa [doobPositiveAInfinity] using tendsto_atTop_iSup hm

/-! ### Lines 1750–1767: the truncation time and the stopped martingale -/

/-- `T_R = inf {n ≥ 0 : A_{n+1} > R}` (with `inf ∅ = ∞`). -/
theorem doobPositiveDriftTruncationTime_spec
    {Ω : Type*} (A : ℕ → Ω → ℝ) (R : ℝ) (ω : Ω) :
    (doobPositiveDriftTruncationTime A R ω = ⊤ ↔ ∀ k, A (k + 1) ω ≤ R) ∧
    ∀ n : ℕ, (doobPositiveDriftTruncationTime A R ω = n ↔
      R < A (n + 1) ω ∧ ∀ k < n, A (k + 1) ω ≤ R) := by
  classical
  unfold doobPositiveDriftTruncationTime
  by_cases h : ∃ k, R < A (k + 1) ω
  · rw [dite_eq_left h]
    refine ⟨⟨fun h' => (WithTop.coe_ne_top h').elim, fun h' => ?_⟩, fun n => ?_⟩
    · obtain ⟨k, hk⟩ := h; exact absurd (h' k) (not_le.mpr hk)
    · have key : Nat.find h = n ↔ (R < A (n + 1) ω ∧ ∀ k < n, A (k + 1) ω ≤ R) := by
        rw [Nat.find_eq_iff]; simp only [not_lt]
      rw [← key]
      exact WithTop.coe_inj
  · rw [dite_eq_right h]
    have h2 : ∀ k, A (k + 1) ω ≤ R := fun k => not_lt.mp fun hk => h ⟨k, hk⟩
    exact ⟨⟨fun _ => h2, fun _ => rfl⟩, fun n => ⟨fun h' => (WithTop.top_ne_coe h').elim,
      fun h' => absurd (h2 n) (not_le.mpr h'.1)⟩⟩

/-- Lines 1750–1767.  For `R ≥ 0` (the source takes `R > 0`): `T_R` is a
stopping time because `A` is predictable; `A_{n∧T} ≤ R` (`A` increasing from
`0`); `M_{n∧T} = Y_{n∧T} - Y₀ - A_{n∧T}`, so `|M_{n∧T}| ≤ 1 + R`; `M^T` is a
martingale (Doob's stopping theorem), hence a square-integrable martingale. -/
theorem source_psm_truncation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f))
    (R : ℝ) (hR : 0 ≤ R) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    let A := doobExistencePredictablePart ℱ μ Y
    let M := doobExistenceMartingalePart ℱ μ Y
    let T := doobPositiveDriftTruncationTime A R
    IsStoppingTime ℱ T ∧
    (∀ n ω, doobPositiveDriftStoppedAt A T n ω ≤ R) ∧
    (∀ n ω, doobPositiveMartingaleStoppedAt M T n ω =
      Y (min n (WithTop.untopD n (T ω))) ω - Y 0 ω - doobPositiveDriftStoppedAt A T n ω) ∧
    (∀ n, ∀ᵐ ω ∂μ, |doobPositiveMartingaleStoppedAt M T n ω| ≤ 1 + R) ∧
    Martingale (fun n ω => doobPositiveMartingaleStoppedAt M T n ω) ℱ μ ∧
    (∀ n, MemLp (fun ω => doobPositiveMartingaleStoppedAt M T n ω) 2 μ) := by
  intro Y A M T
  obtain ⟨hDecomp, _, hA0, hMmart, hApred, hAmono, _⟩ :=
    source_psm_doob_decomposition ℱ X hX hXpositive f hStrict hConvex
  have hStop : IsStoppingTime ℱ T := doobPositiveDriftTruncationTime_isStoppingTime ℱ A R hApred
  have hAle : ∀ n ω, doobPositiveDriftStoppedAt A T n ω ≤ R :=
    fun n ω => doobPositiveDriftStoppedAt_le A R hR (fun ω => congrFun hA0 ω) n ω
  have hId : ∀ n ω, doobPositiveMartingaleStoppedAt M T n ω =
      Y (min n (WithTop.untopD n (T ω))) ω - Y 0 ω - doobPositiveDriftStoppedAt A T n ω := by
    intro n ω
    have h := hDecomp (min n (WithTop.untopD n (T ω))) ω
    simp only [doobPositiveMartingaleStoppedAt, doobPositiveDriftStoppedAt]
    linarith
  have hBound : ∀ n, ∀ᵐ ω ∂μ, |doobPositiveMartingaleStoppedAt M T n ω| ≤ 1 + R := by
    intro n
    filter_upwards [hAmono] with ω hω
    have hA := hAle n ω
    have hA0' : 0 ≤ doobPositiveDriftStoppedAt A T n ω := by
      have := hω (Nat.zero_le (min n (WithTop.untopD n (T ω))))
      have h0 : A 0 ω = 0 := congrFun hA0 ω
      change A 0 ω ≤ A (min n (WithTop.untopD n (T ω))) ω at this
      simp only [doobPositiveDriftStoppedAt]
      linarith
    have h1 := doobPositiveTransform_range f (X (min n (WithTop.untopD n (T ω))) ω)
    have h2 := doobPositiveTransform_range f (X 0 ω)
    rw [hId n ω, abs_le]
    change -(1 + R) ≤ doobPositiveTransformReal f (X (min n (WithTop.untopD n (T ω))) ω) -
        doobPositiveTransformReal f (X 0 ω) - doobPositiveDriftStoppedAt A T n ω ∧
      doobPositiveTransformReal f (X (min n (WithTop.untopD n (T ω))) ω) -
        doobPositiveTransformReal f (X 0 ω) - doobPositiveDriftStoppedAt A T n ω ≤ 1 + R
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hMart : Martingale (fun n ω => doobPositiveMartingaleStoppedAt M T n ω) ℱ μ :=
    doobPositiveDriftStoppedMartingale ℱ M A hMmart R hApred
  refine ⟨hStop, hAle, hId, hBound, hMart, fun n => ?_⟩
  exact MemLp.of_bound ((hMart.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
    (1 + R) ((hBound n).mono fun ω h => by simpa [Real.norm_eq_abs] using h)

end ProSto.Martingales
