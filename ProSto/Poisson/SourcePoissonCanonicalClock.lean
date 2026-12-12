import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonFinitePast
import ProSto.Poisson.PpsWeakMarkovInfiniteWaitBlockLaw
set_option linter.style.haveILetI false

/-! Source `pps-markov-faible`: the actual canonical iid waiting law, and
the measurable full residual sequence at a deterministic observation time. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

def sourcePoissonWaitLaw (rate : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => expMeasure rate)

theorem sourcePoissonWaitLaw_isProbability (rate : ℝ) (hr : 0 < rate) :
    IsProbabilityMeasure (sourcePoissonWaitLaw rate) := by
  haveI := isProbabilityMeasure_expMeasure hr
  unfold sourcePoissonWaitLaw
  infer_instance

theorem sourcePoissonWaitLaw_coordinate_law (rate : ℝ) (hr : 0 < rate) (i : ℕ) :
    HasLaw (fun w : ℕ → ℝ => w i) (expMeasure rate) (sourcePoissonWaitLaw rate) := by
  haveI := isProbabilityMeasure_expMeasure hr
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure rate) i).hasLaw

theorem sourcePoissonWaitLaw_independent (rate : ℝ) (hr : 0 < rate) :
    iIndepFun (fun i (w : ℕ → ℝ) => w i) (sourcePoissonWaitLaw rate) := by
  haveI := isProbabilityMeasure_expMeasure hr
  exact iIndepFun_infinitePi (X := fun _ : ℕ => id) (fun _ => measurable_id)

theorem sourcePoissonWaitLaw_good_ae (rate : ℝ) (hr : 0 < rate) :
    ∀ᵐ w ∂sourcePoissonWaitLaw rate, (∀ i, 0 < w i) ∧
      (∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) := by
  haveI := sourcePoissonWaitLaw_isProbability rate hr
  exact sourcePoisson_clock_good_ae (sourcePoissonWaitLaw rate) (fun i w => w i) rate hr
    (sourcePoissonWaitLaw_coordinate_law rate hr) (sourcePoissonWaitLaw_independent rate hr)

/-- The actual random residual wait sequence at time s. -/
def sourcePoissonResidualAt (s : ℝ≥0) (w : ℕ → ℝ) : ℕ → ℝ :=
  sourcePoissonResidual w (sourcePoissonCount w s) s

theorem measurable_sourcePoissonResidual_fixed (m : ℕ) (s : ℝ) :
    Measurable (fun w => sourcePoissonResidual w m s) := by
  apply measurable_pi_iff.mpr
  intro j
  unfold sourcePoissonResidual
  split_ifs
  · exact (measurable_pi_apply m).sub (measurable_const.sub (measurable_sourcePoissonArrival m))
  · exact measurable_pi_apply _

theorem measurable_sourcePoissonResidualAt (s : ℝ≥0) : Measurable (sourcePoissonResidualAt s) := by
  have h : Measurable (fun p : (ℕ → ℝ) × ℕ => sourcePoissonResidual p.1 p.2 s) :=
    measurable_from_prod_countable_left
      (f := fun p : (ℕ → ℝ) × ℕ => sourcePoissonResidual p.1 p.2 s)
      (fun m => measurable_sourcePoissonResidual_fixed m s)
  have h2 : sourcePoissonResidualAt s =
      (fun p : (ℕ → ℝ) × ℕ => sourcePoissonResidual p.1 p.2 s) ∘
        (fun w => (w, sourcePoissonCount w s)) := rfl
  rw [h2]
  exact h.comp (measurable_id.prodMk (measurable_sourcePoissonCount s))

/-- The observed residual sequence is the exact finite-vector shift used by
source memorylessness after fixing the number of completed arrivals. -/
theorem sourcePoissonResidualAt_prefix (s : ℝ≥0) (w : ℕ → ℝ) (m n : ℕ)
    (hm : sourcePoissonCount w s = m) :
    (fun j : Fin (n+1) => sourcePoissonResidualAt s w j.val) =
      ppsShiftResidualVector (n := n)
        (s - ppsFixedPrefixTime (fun i : Fin m => w i.val))
        (fun j : Fin (n+1) => w (m+j.val)) := by
  funext j
  have ht : ppsFixedPrefixTime (fun i : Fin m => w i.val) = sourcePoissonArrival w m :=
    Fin.sum_univ_eq_sum_range w m
  by_cases hj : j = 0
  · subst j
    simp [sourcePoissonResidualAt, hm, sourcePoissonResidual, ppsShiftResidualVector, ht]
  · have hv : j.val ≠ 0 := by intro h; exact hj (Fin.ext h)
    simp [sourcePoissonResidualAt, hm, sourcePoissonResidual, ppsShiftResidualVector, hj, hv]

end ProSto.Poisson
