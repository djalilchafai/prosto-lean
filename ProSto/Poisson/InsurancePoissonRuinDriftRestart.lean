import ProSto.Poisson.InsurancePoissonRuinDriftIndependence
import Mathlib.Order.Filter.IsBounded

/-! Actual first-arrival decomposition in the positive-safety argument,
examen-prosto-2025-2026.tex:134–135. The whole post-wait height depends only on
all claims and the waits after the first one. Bounds below are derived from
an actual walk limit; they are not source endpoint premises. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- First claim plus subsequent embedded increments, before deducting pE₁. -/
def insuranceRuinRestartHeight (X futureWaits : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), X i)-p*(∑ i ∈ Finset.range n, futureWaits i)

theorem insuranceRuinDrift_first_arrival_identity (w X : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    insuranceRuinWalk w X p (n+1) =
      insuranceRuinRestartHeight X (fun i => w (i+1)) p n-p*w 0 := by
  have hw : (∑ i ∈ Finset.range (n+1), w i) =
      w 0+(∑ i ∈ Finset.range n, w (i+1)) := by
    simpa [add_comm] using Finset.sum_range_succ' w n
  rw [insuranceRuinWalk_eq_sum_sub_arrival]
  unfold sourcePoissonArrival insuranceRuinRestartHeight
  rw [hw]
  ring

theorem measurable_insuranceRuinRestartSequence (p : ℝ) :
    Measurable (fun u : (ℕ → ℝ) × (ℕ → ℝ) =>
      fun n => insuranceRuinRestartHeight u.1 u.2 p n) := by
  apply measurable_pi_iff.mpr
  intro n
  unfold insuranceRuinRestartHeight
  fun_prop

/-- The actual first wait is independent of every post-wait height at once. -/
theorem insuranceRuinDrift_first_wait_independent_restart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (hiE : iIndepFun E P)
    (hXE : IndepFun (fun ω n => X n ω) (fun ω n => E n ω) P) (p : ℝ) :
    IndepFun (E 0) (fun ω n =>
      insuranceRuinRestartHeight (fun i => X i ω) (fun i => E (i+1) ω) p n) P := by
  have hC : Measurable (fun ω n => X n ω) := measurable_pi_iff.mpr hX
  have hT : Measurable (fun ω n => E (n+1) ω) := measurable_pi_iff.mpr (fun n => hE (n+1))
  have hCT : IndepFun (fun ω n => X n ω) (fun ω => (E 0 ω,fun n => E (n+1) ω)) P :=
    hXE.comp measurable_id (show Measurable (fun e : ℕ → ℝ => (e 0,fun n => e (n+1))) by fun_prop)
  have hr := insuranceRuinDrift_independent_regroup P _ _ _ hC (hE 0) hT hCT
    (insuranceRuinDrift_head_independent_tail P E hE hiE)
  exact hr.comp measurable_id (measurable_insuranceRuinRestartSequence p)

/-- Negative actual walk drift gives an ordinary finite bound on every
post-wait height, with no totalized real-supremum shortcut. -/
theorem insuranceRuinDrift_restart_bounded_of_atBot (w X : ℕ → ℝ) (p : ℝ)
    (h : Tendsto (insuranceRuinWalk w X p) atTop atBot) :
    ∃ R : ℕ, ∀ n, insuranceRuinRestartHeight X (fun i => w (i+1)) p n ≤ (R:ℝ) := by
  obtain ⟨r,hr⟩ := bddAbove_range_of_tendsto_atTop_atBot h
  obtain ⟨R,hR⟩ := exists_nat_gt (r+p*w 0)
  refine ⟨R,fun n => ?_⟩
  have hs := hr (mem_range_self (n+1))
  rw [insuranceRuinDrift_first_arrival_identity] at hs
  linarith

/-- A sufficiently long actual first wait makes the whole future safe.
Capital0 and the strict negativity definition of ruin are retained. -/
theorem insuranceRuinDrift_safe_first_wait (w X : ℕ → ℝ) (c p : ℝ) (hc : 0 ≤ c) (hp : 0 < p)
    (hw : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (R : ℝ) (hR : ∀ n, insuranceRuinRestartHeight X (fun i => w (i+1)) p n ≤ R)
    (hwait : R/p < w 0) : insuranceRuinTime w X c p = ⊤ := by
  have hmul : R < p*w 0 := by
    have hh := (div_lt_iff₀ hp).mp hwait
    simpa [mul_comm] using hh
  have hs : ∀ n, insuranceRuinWalk w X p n ≤ c := by
    intro n
    cases n with
    | zero => simpa [insuranceRuinWalk] using hc
    | succ n =>
      rw [insuranceRuinDrift_first_arrival_identity]
      exact (sub_neg.mpr ((hR n).trans_lt hmul)).le.trans hc
  have hnot : ¬ (c:EReal) < insuranceRuinWalkSup w X p := by
    rw [insuranceRuinWalkSup_gt_iff]
    rintro ⟨n,hn⟩
    exact hn.not_ge (hs n)
  have hτ : ¬ insuranceRuinTime w X c p < ⊤ :=
    fun hτ => hnot ((insuranceRuin_pathwise_event w X c p hp.le hw hu).mp hτ)
  exact top_unique (le_of_not_gt hτ)

end ProSto.Poisson
