import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# The independent-increment conditional-mean step for the Brownian Doob argument

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 860–864.  The source
applies Doob to a time-shifted Brownian martingale.  This file isolates the
first probabilistic step: future increments have conditional mean zero given
the past path.  The measurability of the path-valued maps is made explicit;
`IsBrownianReal` currently supplies coordinatewise a.e. measurability and
almost-sure continuity, not raw measurability of these maps on an arbitrary
underlying measurable space.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option maxHeartbeats 500000
set_option linter.style.haveILetI false

namespace ProSto.Brownian

/-- A future Brownian increment has conditional mean zero given the whole
past path.  This is the conditional-expectation form of the independent
increments step needed to establish the sampled Brownian martingale before
using Doob's inequality. -/
theorem brownian_increment_condExp_past_eq_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) (hst : s ≤ t)
    (hFuture : Measurable (fun ω (u : ℝ≥0) => B (s + u) ω - B s ω))
    (hPast : Measurable (fun ω (u : Set.Iic s) => B u.1 ω)) :
    P[fun ω => B t ω - B s ω |
      MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u.1 ω) inferInstance]
      =ᵐ[P] fun _ => 0 := by
  -- The underlying path-valued maps are measurable in this statement.  This
  -- is the exact pointwise measurability interface needed by Mathlib's
  -- `condExp_indep_eq`; it is not inferred from coordinatewise a.e.
  -- measurability alone.
  let futurePath : Ω → ℝ≥0 → ℝ := fun ω u => B (s + u) ω - B s ω
  let pastPath : Ω → Set.Iic s → ℝ := fun ω u => B u.1 ω
  let mFuture : MeasurableSpace Ω :=
    MeasurableSpace.comap futurePath (MeasurableSpace.pi)
  let mPast : MeasurableSpace Ω :=
    MeasurableSpace.comap pastPath (MeasurableSpace.pi)
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  letI : IsProbabilityMeasure P := hP
  have hIndep : Indep mFuture mPast P := by
    exact hB.indepFun_shift s
  have hFutureLe : mFuture ≤ mΩ := by
    change MeasurableSpace.pi.comap futurePath ≤ mΩ
    exact hFuture.comap_le
  have hPastLe : mPast ≤ mΩ := by
    change MeasurableSpace.pi.comap pastPath ≤ mΩ
    exact hPast.comap_le
  have hEval : Measurable (fun x : ℝ≥0 → ℝ => x (t - s)) :=
    measurable_pi_apply (t - s)
  have hPathMeas : Measurable[mFuture] futurePath :=
    comap_measurable futurePath
  have hCoord : Measurable[mFuture] (fun ω => futurePath ω (t - s)) :=
    hEval.comp hPathMeas
  have hStrong : StronglyMeasurable[mFuture] (fun ω => futurePath ω (t - s)) :=
    hCoord.stronglyMeasurable
  have hMean : ∫ ω, (B t ω - B s ω) ∂P = 0 := by
    rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s),
      hB.integral_eval, hB.integral_eval, sub_self]
  have hIndepCE := condExp_indep_eq hFutureLe hPastLe hStrong hIndep
  have hTime : s + (t - s) = t := by exact add_tsub_cancel_of_le hst
  have hPoint : (fun ω => futurePath ω (t - s)) = fun ω => B t ω - B s ω := by
    funext ω
    simp [futurePath, hTime]
  rw [hPoint] at hIndepCE
  simpa [mPast, hMean] using hIndepCE

end ProSto.Brownian
