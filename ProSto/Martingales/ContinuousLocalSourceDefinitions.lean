import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.WithTop

/-! Intrinsic interfaces for the continuous-local-martingale remark at
ch-brownien.tex848–851. These definitions are prerequisites only: existence
and uniqueness of brackets, and the general bracket SLLN, are not asserted.
A finite random initial value is retained without requiring its integrability;
localization applies to the centered process M-M₀. No completion or usualness
of the supplied filtration is an input. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A genuine stopping-time localizing sequence. Divergence tests every finite
physical time; it does not mean eventually attaining the value infinity. -/
structure SourceContinuousLocalizingSequence (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) where
  time : ℕ → Ω → WithTop ℝ≥0
  stopping : ∀ n, IsStoppingTime F (time n)
  monotone_ae : ∀ᵐ ω ∂P, Monotone (fun n => time n ω)
  diverges_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ time n ω

/-- Continuous local martingales from an arbitrary finite original initial
value. The actual stopped centered processes must be genuine martingales. -/
def IsSourceContinuousLocalMartingale (F : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted F M ∧ (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
    ∃ L : SourceContinuousLocalizingSequence F P,
      ∀ n, Martingale (stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n)) F P

/-- Standard intrinsic compensated-square characterization of a candidate
continuous bracket. Existence/uniqueness for the source class remains a
separate obligation; no growth or SLLN contract is part of this predicate. -/
structure IsSourceContinuousBracket (F : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M A : ℝ≥0 → Ω → ℝ) : Prop where
  local_martingale : IsSourceContinuousLocalMartingale F P M
  adapted : StronglyAdapted F A
  continuous_ae : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)
  zero_ae : ∀ᵐ ω ∂P, A 0 ω=0
  monotone_ae : ∀ᵐ ω ∂P, Monotone (fun t => A t ω)
  compensated_local : IsSourceContinuousLocalMartingale F P
    (fun t ω => (M t ω-M 0 ω)^2-A t ω)

lemma IsSourceContinuousBracket.nonnegative_ae {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (hA : IsSourceContinuousBracket F P M A) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ A t ω := by
  filter_upwards [hA.zero_ae,hA.monotone_ae] with ω h0 hm
  intro t
  simpa only [h0] using hm (show (0 : ℝ≥0) ≤ t from bot_le)

/-- The divergence event used in the French statement; no measurability is
postulated here. Its eventual-growth meaning is expressed on actual paths. -/
def sourceContinuousBracketDiverges (A : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  Tendsto (fun t => A t ω) atTop atTop

end
end ProSto.Martingales
