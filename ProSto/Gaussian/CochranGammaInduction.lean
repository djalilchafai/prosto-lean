import ProSto.Gaussian.CochranDiagonalizationBridge
import Mathlib.MeasureTheory.Group.Convolution

/-!
# The gamma induction behind the chi-square law

Source: `ch-gaussiennes.tex`, Cochran proof, lines 341–342. Mathlib supplies
`gammaMeasure` but not its convolution formula or the square-normal law. This
module isolates those two analytic calculations and proves the finite gamma
induction from them. It does not assert that either analytic calculation has
already been proved, and it does not use the source's footnote argument.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace ProSto.Gaussian

/-- Law of the square of one standard normal variable. -/
noncomputable def standardNormalSquareLaw : Measure ℝ :=
  (gaussianReal 0 1).map (fun x : ℝ => x ^ 2)

/-- The law of the sum of `n` independent standard-normal squares, expressed
as the `n`-fold additive convolution of the one-coordinate law. -/
noncomputable def iteratedStandardNormalSquareLaw : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => iteratedStandardNormalSquareLaw n ∗ standardNormalSquareLaw

/-- The proposed gamma law at each degree, kept separate from the course's
chi-square law until the analytic induction hypotheses are proved. -/
noncomputable def gammaInductionTarget (d : ℕ) : Measure ℝ :=
  if d = 0 then Measure.dirac 0
  else ProbabilityTheory.gammaMeasure ((d : ℝ) / 2) (1 / 2)

/-- Exact base analytic calculation needed for the chi-square induction:
the square of a standard normal has the Gamma(1/2, rate 1/2) law. -/
def StandardNormalSquareIsGamma : Prop :=
  standardNormalSquareLaw = ProbabilityTheory.gammaMeasure (1 / 2) (1 / 2)

/-- Exact analytic convolution formula needed for the induction step. Its
proof is the beta-integral calculation for gamma densities. -/
def GammaHalfConvolution (a : ℝ) : Prop :=
  (ProbabilityTheory.gammaMeasure a (1 / 2) ∗
    ProbabilityTheory.gammaMeasure (1 / 2) (1 / 2)) =
      ProbabilityTheory.gammaMeasure (a + 1 / 2) (1 / 2)

/-- Inductively convolving the one-coordinate square law gives the proposed
gamma measure. This is only the gamma side of the course's identification;
the source chi-square law is separately defined in
`CochranDiagonalizationBridge` as a sum-of-squares law. Only the one-dimensional
square-normal calculation and gamma convolution identity remain as analytic
hypotheses. -/
theorem iteratedStandardNormalSquareLaw_eq_gammaInductionTarget
    (hSquare : StandardNormalSquareIsGamma)
    (hGammaConv : ∀ a : ℝ, 0 < a → GammaHalfConvolution a) :
    ∀ n : ℕ, iteratedStandardNormalSquareLaw n = gammaInductionTarget n := by
  intro n
  induction n with
  | zero => simp [iteratedStandardNormalSquareLaw, gammaInductionTarget]
  | succ n ih =>
      rw [iteratedStandardNormalSquareLaw, ih]
      have hSq : standardNormalSquareLaw =
          ProbabilityTheory.gammaMeasure (1 / 2) (1 / 2) := by
        exact hSquare
      cases n with
      | zero =>
          rw [hSq]
          have hhalf : 0 < (1 : ℝ) / 2 := by norm_num
          letI := isProbabilityMeasure_gammaMeasure hhalf hhalf
          rw [show gammaInductionTarget 0 = Measure.dirac 0 by simp [gammaInductionTarget],
            show gammaInductionTarget 1 = ProbabilityTheory.gammaMeasure (1 / 2) (1 / 2) by
              simp [gammaInductionTarget]]
          rw [Measure.dirac_conv]
          simp
      | succ k =>
          have ha : 0 < ((Nat.succ k : ℕ) : ℝ) / 2 := by positivity
          have hconv := hGammaConv (((Nat.succ k : ℕ) : ℝ) / 2) ha
          change ProbabilityTheory.gammaMeasure (((Nat.succ k : ℕ) : ℝ) / 2) (1 / 2) ∗
            standardNormalSquareLaw = gammaInductionTarget (Nat.succ (Nat.succ k))
          rw [hSq]
          change ProbabilityTheory.gammaMeasure (((Nat.succ k : ℕ) : ℝ) / 2) (1 / 2) ∗
            ProbabilityTheory.gammaMeasure (1 / 2) (1 / 2) =
              ProbabilityTheory.gammaMeasure
                ((((Nat.succ k : ℕ) : ℝ) / 2) + 1 / 2) (1 / 2) at hconv
          simpa [gammaInductionTarget, Nat.succ_ne_zero, Nat.cast_add, Nat.cast_one,
            Nat.cast_succ, add_div] using hconv

end ProSto.Gaussian
