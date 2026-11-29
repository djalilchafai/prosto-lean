import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Rational-time supremum on a dyadic Brownian block

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 864–879.  The source
uses the supremum of `|B_t/t|` over a dyadic interval.  Since Brownian
coordinates are only known to be a.e. measurable on the raw probability
space, this file first constructs the squared supremum as an `AEMeasurable`
`ℝ≥0∞`-valued function.  It does not silently complete the probability space.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProSto.Brownian

noncomputable section

/-- Clamp a rational time to the dyadic block.  The image of this map is dense
in the block because rational numbers are dense in the real line. -/
def dyadicRationalBlockTime (n : ℕ) (q : ℚ) : ℝ≥0 :=
  ⟨min ((2 : ℝ≥0) ^ (n + 1) : ℝ)
      (max ((2 : ℝ≥0) ^ n : ℝ) (q : ℝ)),
    le_min (by positivity) (le_trans (by positivity) (le_max_left _ _))⟩

theorem dyadicRationalBlockTime_mem (n : ℕ) (q : ℚ) :
    (2 : ℝ≥0) ^ n ≤ dyadicRationalBlockTime n q ∧
      dyadicRationalBlockTime n q ≤ (2 : ℝ≥0) ^ (n + 1) := by
  constructor
  · change (2 : ℝ) ^ n ≤ min ((2 : ℝ) ^ (n + 1)) (max ((2 : ℝ) ^ n) (q : ℝ))
    apply le_min
    · exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    · exact le_max_left _ _
  · change min ((2 : ℝ) ^ (n + 1)) (max ((2 : ℝ) ^ n) (q : ℝ)) ≤ (2 : ℝ) ^ (n + 1)
    exact min_le_left _ _

/-- Squared ratio at the clipped rational time in the dyadic block
`[2^n, 2^(n+1)]`. -/
def dyadicRationalRatioSq {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (q : ℚ) (ω : Ω) : ℝ≥0∞ :=
  let t := dyadicRationalBlockTime n q
  ENNReal.ofReal ((B t ω / (t : ℝ)) ^ 2)

/-- The dyadic block supremum over rational times.  Continuity identifies this
with the full interval supremum on continuous paths; this definition is the
countable representative used for measurability and monotone-limit arguments. -/
def dyadicRationalBlockSup {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ q : ℚ, dyadicRationalRatioSq B n q ω

theorem aemeasurable_dyadicRationalBlockSup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    AEMeasurable (dyadicRationalBlockSup B n) P := by
  apply AEMeasurable.iSup
  intro q
  let t := dyadicRationalBlockTime n q
  have hEq : (fun ω => dyadicRationalRatioSq B n q ω) =
        fun ω => ENNReal.ofReal ((B t ω / (t : ℝ)) ^ 2) := by
    funext ω
    simp [dyadicRationalRatioSq, t]
  change AEMeasurable (fun ω => dyadicRationalRatioSq B n q ω) P
  rw [hEq]
  have hcoord : AEMeasurable (fun ω => B t ω) P :=
    hB.toIsPreBrownianReal.aemeasurable t
  have houter : Measurable (fun x : ℝ =>
      ENNReal.ofReal ((x / (t : ℝ)) ^ 2)) := by fun_prop
  simpa only [Function.comp_def] using houter.comp_aemeasurable hcoord

/-- A measurable representative of the rational supremum on the original
probability space.  This uses `AEMeasurable.mk`, not completion of the σ-algebra. -/
noncomputable def dyadicRationalBlockSupMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) : Ω → ℝ≥0∞ :=
  (aemeasurable_dyadicRationalBlockSup (P := P) (B := B)
    hB n).mk (dyadicRationalBlockSup B n)

theorem measurable_dyadicRationalBlockSupMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    Measurable (dyadicRationalBlockSupMeasurable hB n) :=
  (aemeasurable_dyadicRationalBlockSup hB n).measurable_mk

theorem dyadicRationalBlockSupMeasurable_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    dyadicRationalBlockSupMeasurable hB n =ᵐ[P] dyadicRationalBlockSup B n :=
  (aemeasurable_dyadicRationalBlockSup hB n).ae_eq_mk.symm

end

end ProSto.Brownian
