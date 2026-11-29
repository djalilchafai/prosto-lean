import ProSto.Martingales.DoobPositiveSourceConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The concrete exponential bijection used in the source proof of
`doobsurmartpos` (ch-martingales.tex:1735–1740). -/

open Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace ProSto.Martingales

noncomputable def doobPositiveExpMap (x : ℝ≥0) : DoobPositiveTransformRange :=
  ⟨Real.exp (-(x : ℝ)), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr x.property)⟩

noncomputable def doobPositiveExpEquiv : ℝ≥0 ≃ DoobPositiveTransformRange :=
  Equiv.ofBijective doobPositiveExpMap (by
    constructor
    · intro x y h
      apply NNReal.coe_injective
      have := Real.exp_injective (congrArg Subtype.val h)
      change -(x : ℝ) = -(y : ℝ) at this
      linarith
    · intro y
      refine ⟨⟨-Real.log y.val, neg_nonneg.mpr (Real.log_nonpos y.property.1.le y.property.2)⟩, ?_⟩
      apply Subtype.ext
      change Real.exp (-(-Real.log y.val)) = y.val
      simpa using Real.exp_log y.property.1)

theorem doobPositiveExpEquiv_strictAnti :
    StrictAnti (fun x : ℝ≥0 => (doobPositiveExpEquiv x).val) := by
  intro x y h
  change Real.exp (-(y : ℝ)) < Real.exp (-(x : ℝ))
  exact Real.exp_lt_exp.mpr (neg_lt_neg (show (x : ℝ) < (y : ℝ) from h))

theorem doobPositiveExpEquiv_convex :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal doobPositiveExpEquiv) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : 0 ≤ a • x + b • y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  change Real.exp (-((a • x + b • y).toNNReal : ℝ)) ≤
    a • Real.exp (-(x.toNNReal : ℝ)) + b • Real.exp (-(y.toNNReal : ℝ))
  rw [Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy, Real.coe_toNNReal _ hxy]
  convert h using 1
  simp only [smul_eq_mul]
  congr 1
  ring

/-- All three conclusions of `doobsurmartpos`, with no auxiliary transform
as a hypothesis. The exponential construction discharges the source choice. -/
theorem positiveSupermartingale_source_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n) :
    ∃ Xlim : Ω → ℝ,
      (0 ≤ᵐ[μ] Xlim) ∧ Integrable Xlim μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xlim ω))) ∧
      (∀ n, μ[Xlim | ℱ n] ≤ᵐ[μ] X n) ∧
      (∀ n, (∫ ω, Xlim ω ∂μ) ≤ ∫ ω, X n ω ∂μ) ∧
      (Tendsto (fun n => eLpNorm (X n - Xlim) 1 μ) atTop (𝓝 0) ↔
        UniformIntegrable X 1 μ) := by
  obtain ⟨_, L, _, hconv, hint, _, hfinite, hcond, hiff⟩ :=
    doobPositiveSource_convergence ℱ X hX hXpositive doobPositiveExpEquiv
      doobPositiveExpEquiv_strictAnti doobPositiveExpEquiv_convex
  refine ⟨fun ω => (L ω).toReal, Filter.Eventually.of_forall (fun ω =>
    ENNReal.toReal_nonneg), hint, ?_, hcond, ?_, hiff⟩
  · filter_upwards [hconv, hfinite, ae_all_iff.mpr hXpositive] with ω hc hf hp
    have ht := (ENNReal.tendsto_toReal hf.ne).comp hc
    change Tendsto (fun n => (ENNReal.ofReal (X n ω)).toReal) atTop (𝓝 (L ω).toReal) at ht
    have heq : (fun n => (ENNReal.ofReal (X n ω)).toReal) = (fun n => X n ω) :=
      funext fun n => ENNReal.toReal_ofReal (hp n)
    rw [heq] at ht
    exact ht
  · intro n
    calc
      (∫ ω, (L ω).toReal ∂μ) = ∫ ω, μ[(fun ω => (L ω).toReal) | ℱ n] ω ∂μ :=
        (integral_condExp (ℱ.le n)).symm
      _ ≤ ∫ ω, X n ω ∂μ := integral_mono_ae integrable_condExp (hX.integrable n) (hcond n)

end ProSto.Martingales
