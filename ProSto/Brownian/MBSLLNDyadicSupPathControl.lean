import ProSto.Brownian.MBSLLNDyadicRationalSup
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Pathwise control by the rational dyadic supremum

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 864–870. This file bounds
every pointwise value on the full block by the countable rational supremum on
each continuous path. The continuous Doob moment estimate is separate.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProSto.Brownian

noncomputable section

/-- Monotone convergence is the passage from the finite-grid Doob bounds to
the countable dense-time supremum.  The concrete dyadic grid family is kept as
an explicit input until its embedding into the Brownian grid martingale is
assembled. -/
theorem lintegral_iSup_le_of_monotone_grid_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ℕ → Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (hMeas : ∀ m, AEMeasurable (F m) μ)
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun m => F m ω))
    (hBound : ∀ m, ∫⁻ ω, F m ω ∂μ ≤ C) :
    ∫⁻ ω, ⨆ m, F m ω ∂μ ≤ C := by
  rw [lintegral_iSup' hMeas hMono]
  exact iSup_le hBound

/-- Continuous clamping of real times into the dyadic interval, viewed as a
nonnegative time. -/
def dyadicBlockClip (n : ℕ) (x : ℝ) : ℝ≥0 :=
  ⟨min ((2 : ℝ≥0) ^ (n + 1) : ℝ)
      (max ((2 : ℝ≥0) ^ n : ℝ) x),
    le_min (by positivity) (le_trans (by positivity) (le_max_left _ _))⟩

theorem dyadicBlockClip_mem (n : ℕ) (x : ℝ) :
    (2 : ℝ≥0) ^ n ≤ dyadicBlockClip n x ∧
      dyadicBlockClip n x ≤ (2 : ℝ≥0) ^ (n + 1) := by
  constructor
  · change (2 : ℝ) ^ n ≤ min ((2 : ℝ) ^ (n + 1)) (max ((2 : ℝ) ^ n) x)
    apply le_min
    · exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    · exact le_max_left _ _
  · change min ((2 : ℝ) ^ (n + 1)) (max ((2 : ℝ) ^ n) x) ≤ (2 : ℝ) ^ (n + 1)
    exact min_le_left _ _

theorem dyadicBlockClip_eq_rationalTime (n : ℕ) (q : ℚ) :
    dyadicBlockClip n (q : ℝ) = dyadicRationalBlockTime n q := rfl

theorem continuous_dyadicBlockClip (n : ℕ) : Continuous (dyadicBlockClip n) := by
  exact Continuous.subtype_mk (by fun_prop) (fun x =>
    le_min (by positivity) (le_trans (by positivity) (le_max_left _ _)))

/-- Ratio along a path after clamping the time to a dyadic block. -/
def dyadicBlockRatioPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  B (dyadicBlockClip n x) ω / (dyadicBlockClip n x : ℝ)

theorem continuous_dyadicBlockRatioPath
    {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hPath : Continuous (fun t : ℝ≥0 => B t ω)) :
    Continuous (dyadicBlockRatioPath B n ω) := by
  have hClip := continuous_dyadicBlockClip n
  have hNumerator : Continuous (fun x : ℝ => B (dyadicBlockClip n x) ω) :=
    hPath.comp hClip
  have hDenominator : Continuous (fun x : ℝ => (dyadicBlockClip n x : ℝ)) :=
    continuous_subtype_val.comp hClip
  have hNonzero : ∀ x, (dyadicBlockClip n x : ℝ) ≠ 0 := by
    intro x
    have hx := (dyadicBlockClip_mem n x).1
    have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) _
    exact ne_of_gt (lt_of_lt_of_le hpos hx)
  exact hNumerator.div hDenominator hNonzero

theorem dyadicRationalBlockSup_controls_path
    {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hPath : Continuous (fun t : ℝ≥0 => B t ω))
    (t : ℝ≥0)
    (ht : (2 : ℝ≥0) ^ n ≤ t ∧ t ≤ (2 : ℝ≥0) ^ (n + 1)) :
    ENNReal.ofReal ((B t ω / (t : ℝ)) ^ 2) ≤ dyadicRationalBlockSup B n ω := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((dyadicBlockRatioPath B n ω x) ^ 2)
  have hf : Continuous f := by
    dsimp [f]
    exact ENNReal.continuous_ofReal.comp
      ((continuous_dyadicBlockRatioPath B n ω hPath).pow 2)
  have hDense : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have hsup : (⨆ q : ℚ, f q) = ⨆ x : ℝ, f x := by
    change Dense (Set.range (fun q : ℚ => (q : ℝ))) at hDense
    calc
      (⨆ q : ℚ, f (q : ℝ)) = ⨆ s : Set.range (fun q : ℚ => (q : ℝ)), f s :=
        (iSup_range' f (fun q : ℚ => (q : ℝ))).symm
      _ = ⨆ x : ℝ, f x := hDense.ciSup' hf
  have hclip : dyadicBlockClip n (t : ℝ) = t := by
    apply Subtype.ext
    simp only [dyadicBlockClip]
    change min ((2 : ℝ) ^ (n + 1)) (max ((2 : ℝ) ^ n) (t : ℝ)) = (t : ℝ)
    have htlo : (2 : ℝ) ^ n ≤ (t : ℝ) := by exact_mod_cast ht.1
    have hthi : (t : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast ht.2
    rw [max_eq_right htlo, min_eq_right hthi]
  have hle : f (t : ℝ) ≤ ⨆ q : ℚ, f q := by
    rw [hsup]
    exact le_iSup (fun x : ℝ => f x) (t : ℝ)
  have hrepr : f (t : ℝ) = ENNReal.ofReal ((B t ω / (t : ℝ)) ^ 2) := by
    simp [f, dyadicBlockRatioPath, hclip]
  have hq : ∀ q : ℚ, f q = dyadicRationalRatioSq B n q ω := by
    intro q
    simp [f, dyadicBlockRatioPath, dyadicRationalRatioSq, dyadicBlockClip_eq_rationalTime]
  calc
    ENNReal.ofReal ((B t ω / (t : ℝ)) ^ 2) = f (t : ℝ) := hrepr.symm
    _ ≤ ⨆ q : ℚ, f q := hle
    _ = ⨆ q : ℚ, dyadicRationalRatioSq B n q ω := by simp_rw [hq]
    _ = dyadicRationalBlockSup B n ω := rfl

end

end ProSto.Brownian
