import ProSto.Martingales.DoobPositiveTransformSubmartingale

/-!
# Contracts of the source bijection in `doobsurmartpos`

Source: `ch-martingales.tex:1732–1735`.  The transform is a convex, strictly
decreasing bijection `[0,∞) → (0,1]`.  This module derives its antitonicity,
range bound, endpoint value, continuity at zero, and continuity of the real
extension used by the Jensen module.  In particular, continuity is not an
extra premise: at zero it follows from monotonicity, surjectivity, and the
endpoint value `f(0)=1`; convexity gives continuity at positive points.
-/

open MeasureTheory Set
open scoped NNReal

namespace ProSto.Martingales

/-- A source transform bijection has value in `(0,1]` at every argument. -/
theorem doobPositiveTransform_range
    (f : ℝ≥0 ≃ DoobPositiveTransformRange) (x : ℝ) :
    0 < doobPositiveTransformReal f x ∧ doobPositiveTransformReal f x ≤ 1 := by
  exact (f x.toNNReal).property

/-- Convexity and the source bijection imply all regularity and range
contracts needed by the `Y=f(X)` Jensen step. -/
theorem doobPositiveTransform_source_contracts
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    AntitoneOn (doobPositiveTransformReal f) (Set.Ici (0 : ℝ)) ∧
    Continuous (doobPositiveTransformReal f) ∧
    (∀ x, 0 ≤ x → 0 < doobPositiveTransformReal f x ∧
      doobPositiveTransformReal f x ≤ 1) := by
  let φ : ℝ → ℝ := doobPositiveTransformReal f
  have hStrictOn := doobPositiveTransformReal_strictAnti f hStrict
  have hAnti : AntitoneOn φ (Set.Ici (0 : ℝ)) := hStrictOn.antitoneOn
  have hAtMostOne (x : ℝ) (hx : 0 ≤ x) : φ x ≤ 1 :=
    (doobPositiveTransform_range f x).2
  obtain ⟨z, hz⟩ := f.surjective ⟨1, by norm_num [Set.mem_Ioc]⟩
  have hzReal : φ (z : ℝ) = 1 := by
    change (f (Real.toNNReal (z : ℝ))).val = 1
    rw [Real.toNNReal_coe]
    exact congrArg Subtype.val hz
  have h0 : φ 0 = 1 := by
    apply le_antisymm
    · exact hAtMostOne 0 le_rfl
    · have hle := hAnti (show 0 ∈ Set.Ici (0 : ℝ) by simp)
        (show (z : ℝ) ∈ Set.Ici (0 : ℝ) by exact z.property) (by exact z.property)
      rw [hzReal] at hle
      exact hle
  have hAtZero : ContinuousWithinAt φ (Set.Ici (0 : ℝ)) 0 := by
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let y : ℝ := if ε ≤ 1 then 1 - ε / 2 else (1 / 2 : ℝ)
    have hyPos : 0 < y := by
      by_cases hε1 : ε ≤ 1
      · simp [y, hε1]
        linarith
      · have hε1' : 1 < ε := lt_of_not_ge hε1
        simp [y, hε1]
    have hyLtOne : y < 1 := by
      by_cases hε1 : ε ≤ 1
      · simp [y, hε1]
        linarith
      · simp [y, hε1]
        norm_num
    have hyDist : 1 - y < ε := by
      by_cases hε1 : ε ≤ 1
      · simp [y, hε1]
        linarith
      · have hε1' : 1 < ε := lt_of_not_ge hε1
        simp [y, hε1]
        linarith
    obtain ⟨w, hw⟩ := f.surjective ⟨y, by simpa [Set.mem_Ioc] using And.intro hyPos (le_of_lt hyLtOne)⟩
    have hwVal : φ (w : ℝ) = y := by
      change (f (Real.toNNReal (w : ℝ))).val = y
      rw [Real.toNNReal_coe]
      exact congrArg Subtype.val hw
    have hwPos : 0 < (w : ℝ) := by
      by_contra hn
      have hwZero : (w : ℝ) = 0 := le_antisymm (le_of_not_gt hn) w.property
      have : y = 1 := by simpa [hwZero, h0] using hwVal.symm
      linarith
    refine ⟨(w : ℝ), hwPos, ?_⟩
    intro x hx hxDist
    have hxLt : x < (w : ℝ) := by
      have := abs_lt.mp (by simpa [Real.dist_eq] using hxDist)
      linarith
    have hLower : y ≤ φ x := by
      have h := hAnti (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (le_of_lt hwPos)) hxLt.le
      simpa [hwVal] using h
    have hUpper : φ x ≤ 1 := hAtMostOne x (Set.mem_Ici.mp hx)
    have hAbs : |φ x - φ 0| < ε := by
      rw [h0]
      apply abs_lt.mpr
      constructor <;> linarith
    simpa [Real.dist_eq] using hAbs
  have hContOn : ContinuousOn φ (Set.Ici (0 : ℝ)) :=
    hConvex.continuousOn_Ici hAtZero
  have hCore : Continuous (fun x : ℝ≥0 => (f x).val) := by
    have hCoreOn : ContinuousOn (fun x : ℝ≥0 => φ (x : ℝ)) Set.univ :=
      ContinuousOn.comp (f := Subtype.val) (g := φ) hContOn
        continuous_subtype_val.continuousOn (by intro x hx; exact x.property)
    have hCoreOn' := continuousOn_univ.mp hCoreOn
    convert hCoreOn' using 1
    funext x
    simp [φ, doobPositiveTransformReal]
  have hCont : Continuous φ := by
    change Continuous (fun x : ℝ => (f x.toNNReal).val)
    exact hCore.comp continuous_real_toNNReal
  refine ⟨hAnti, ?_, ?_⟩
  · simpa [φ] using hCont
  · intro x hx
    exact doobPositiveTransform_range f x

/-- Source-facing form of the first step in `doobsurmartpos`: a positive
supermartingale (positivity in the course means coordinatewise almost-sure
nonnegativity) transformed by the course's convex decreasing bijection gives
a bounded submartingale. The convexity and strict decrease are the stated
properties of the source bijection; its antitonicity, range and continuity
contracts are derived above. -/
theorem doobPositiveTransform_of_positive_supermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    Submartingale Y ℱ μ ∧
      (∀ n, 0 ≤ᵐ[μ] Y n ∧ Y n ≤ᵐ[μ] 1) := by
  dsimp
  have hcontracts := doobPositiveTransform_source_contracts f hStrict hConvex
  have hCore := convex_decreasing_transform_of_nonnegative_supermartingale
    ℱ X (doobPositiveTransformReal f) hX hXpositive hConvex hcontracts.1
    hcontracts.2.1 hcontracts.2.2
  simpa [doobPositiveTransformReal] using hCore

end ProSto.Martingales
