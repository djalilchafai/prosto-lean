import ProSto.Martingales.PredictableTransformMartingale

/-!
# Stopping a martingale at a discrete stopping time

Source: `ch-martingales.tex`, proof of Doob's stopping theorem, item (i),
lines 652–663. We use the convention that a discrete stopping time is a
finite-valued map `T : Ω → ℕ` such that `{ω | T ω ≤ n}` belongs to `ℱ n` for
every `n`. The source's integrand is `H k = 1_{T ≥ k}`; hence `H (n+1)` is
`ℱ n`-measurable. The pathwise identity is proved by induction, adding the
next martingale increment exactly when the stopping time has not yet occurred.
The martingale conclusion then invokes item (ii) of `marpon`, already
formalized in `PredictableTransformMartingale.lean`.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The indicator integrand `1_{T ≥ k}` from the course. -/
def doobStoppingIntegrand {Ω : Type*} (T : Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  if k ≤ T ω then 1 else 0

/-- The process stopped at the finite-valued stopping time `T`. -/
def stoppedAt {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  M (min n (T ω)) ω

private theorem discreteTransform_succ_local
    {Ω : Type*} (H M : ℕ → Ω → ℝ) (n : ℕ) :
    (fun ω => discreteTransform H M (n + 1) ω) =
      fun ω => discreteTransform H M n ω + H (n + 1) ω * (M (n + 1) ω - M n ω) := by
  funext ω
  change ∑ k ∈ Finset.Icc 1 (n + 1), H k ω * (M k ω - M (k - 1) ω) = _
  rw [Finset.sum_Icc_succ_top (a := 1) (b := n)
    (f := fun k => H k ω * (M k ω - M (k - 1) ω)) (by omega)]
  rw [show n + 1 - 1 = n by omega]
  rfl

/-- The stopped process is the initial value plus the predictable transform
with integrand `1_{T ≥ k}`. This is the source's pathwise telescoping identity. -/
theorem stoppedAt_eq_initial_add_transform
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) :
    ∀ n ω, stoppedAt M T n ω =
      M 0 ω + discreteTransform (doobStoppingIntegrand T) M n ω := by
  intro n
  induction n with
  | zero =>
      intro ω
      simp [stoppedAt, discreteTransform]
  | succ n ih =>
      intro ω
      have hstop_step :
          stoppedAt M T (n + 1) ω = stoppedAt M T n ω +
            doobStoppingIntegrand T (n + 1) ω * (M (n + 1) ω - M n ω) := by
        by_cases hT : T ω ≤ n
        · have hTnext : T ω ≤ n + 1 := by omega
          have hnot : ¬ n + 1 ≤ T ω := by omega
          simp [stoppedAt, doobStoppingIntegrand, hT, hTnext, hnot]
        · have hnext : n + 1 ≤ T ω := by omega
          have hmin : min n (T ω) = n := Nat.min_eq_left (by omega)
          simp [stoppedAt, doobStoppingIntegrand, hnext, hmin]
      rw [hstop_step, ih ω]
      rw [congrFun (discreteTransform_succ_local (doobStoppingIntegrand T) M n) ω]
      ring

/-- A martingale stopped at a finite-valued discrete stopping time is a
martingale. The proof follows the course's identity and then applies the
bounded predictable-transform result. -/
theorem stopped_martingale_of_stoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n}) :
    Martingale (fun n ω => stoppedAt M T n ω) ℱ μ := by
  let H : ℕ → Ω → ℝ := doobStoppingIntegrand T
  have hH_zero : StronglyMeasurable[ℱ 0] (H 0) := by
    apply stronglyMeasurable_const
  have hH_succ_measurable (n : ℕ) : Measurable[ℱ n] (H (n + 1)) := by
    have heq : H (n + 1) = fun ω => if T ω ≤ n then 0 else 1 := by
      funext ω
      change (if n + 1 ≤ T ω then 1 else 0) = if T ω ≤ n then 0 else 1
      by_cases h : T ω ≤ n
      · simp [h]
      · have hnext : n + 1 ≤ T ω := by omega
        simp [h, hnext]
    rw [heq]
    exact Measurable.ite (hT n) measurable_const measurable_const
  have hH_predictable : IsStronglyPredictable ℱ H :=
    IsStronglyPredictable.of_measurable_add_one hH_zero
      (fun n => (hH_succ_measurable n).stronglyMeasurable)
  have hH_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖H n ω‖ ≤ C := by
    refine ⟨1, by norm_num, ?_⟩
    intro n ω
    simp only [H, doobStoppingIntegrand]
    split_ifs <;> norm_num
  have htransform : Martingale (fun n ω => discreteTransform H M n ω) ℱ μ :=
    predictable_bounded_transform_is_martingale μ ℱ H M hH_predictable hH_bounded hM
  have hinitial : Martingale (fun _ ω => M 0 ω) ℱ μ :=
    martingale_const_fun ℱ μ (hM.stronglyAdapted 0) (hM.integrable 0)
  have hsum : Martingale (fun n ω => M 0 ω + discreteTransform H M n ω) ℱ μ :=
    hinitial.add htransform
  have hstopped_adapted : StronglyAdapted ℱ (fun n ω => stoppedAt M T n ω) := by
    intro n
    change StronglyMeasurable[ℱ n] (fun ω => stoppedAt M T n ω)
    have hfun : (fun ω => stoppedAt M T n ω) =
        fun ω => M 0 ω + discreteTransform H M n ω := by
      funext ω
      exact stoppedAt_eq_initial_add_transform M T n ω
    rw [hfun]
    exact hsum.stronglyAdapted n
  apply hsum.congr hstopped_adapted
  intro n
  exact Filter.Eventually.of_forall fun ω => (stoppedAt_eq_initial_add_transform M T n ω).symm

end ProSto.Martingales
