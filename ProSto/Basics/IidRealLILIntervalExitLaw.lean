import ProSto.Basics.IidRealLILIntervalExitMean
import ProSto.Basics.IidRealLILTwoValuedLaw

/-! The actual Brownian exit distribution, derived from optional stopping,
pathwise endpoints and the original probability measure. Zero endpoints and
the `(0,0)` interval follow the same statement with the Dirac convention.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLILIntervalExit_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) :
    HasLaw (fun ω => B (iidRealLILIntervalExit B a b ω).toNNReal ω)
      (iidRealLILTwoPointLaw a b) P := by
  have hh := iidRealLILIntervalExit_terminal_mean hB hm a b
  exact iidRealLILTwoValuedLaw P _ hh.1.aemeasurable hh.1 a b
    ((iidRealLILIntervalExit_finite_endpoints hB hm a b).mono fun _ h => h.2) hh.2

theorem iidRealLILIntervalExit_terminal_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) :
    (∫ ω, (B (iidRealLILIntervalExit B a b ω).toNNReal ω)^2 ∂P) = (a : ℝ) * b := by
  exact ((iidRealLILIntervalExit_hasLaw hB hm a b).integral_comp
    (f := fun x : ℝ => x^2) (by fun_prop)).trans
      (iidRealLILTwoPointLaw_second_moment a b)

end ProSto.Basics
