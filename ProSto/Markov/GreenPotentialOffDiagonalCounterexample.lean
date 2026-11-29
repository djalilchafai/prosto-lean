import ProSto.Markov.InfiniteVisitsStrongMarkov
import Mathlib.Data.Fin.VecNotation

/-!
# Counterexample to the printed off-diagonal Green formula

Source: `ch-markov.tex:735`, the last sentence of `MarkovGH` (ii).
The frozen source prints `G*(x,y)=ρ(x,y)/(1-ρ(x,y))` off the diagonal.
The three-state stochastic kernel here sends 0 to 1 or 2 with equal
probabilities, and sends both 1 and 2 to the absorbing state 2.
-/

open MeasureTheory
open scoped ENNReal

attribute [local instance] Classical.propDecidable

namespace ProSto.Markov.GreenPotentialOffDiagonalCounterexample

/-- Rows are `(0,1/2,1/2)`, `(0,0,1)` and `(0,0,1)`. -/
noncomputable def transition (x y : Fin 3) : ℝ≥0∞ :=
  if x = 0 then (if y = 1 ∨ y = 2 then 1 / 2 else 0)
  else if y = 2 then 1 else 0

theorem transition_row_sum (x : Fin 3) : ∑' y, transition x y = 1 := by
  rw [tsum_fintype]
  fin_cases x <;> norm_num [transition, Fin.sum_univ_succ, ENNReal.inv_two_add_inv_two]

@[simp] theorem transition_into_zero (x : Fin 3) : transition x 0 = 0 := by
  simp [transition]

/-- No positive-time transition can end at state 0. -/
theorem power_succ_into_zero (n : ℕ) (x : Fin 3) :
    countableKernelPower transition (n + 1) x 0 = 0 := by
  simp [countableKernelPower, countableKernelComp]

/-- The only positive-time visit to state 1 is the single transition from 0. -/
theorem power_succ_into_one (n : ℕ) (x : Fin 3) :
    countableKernelPower transition (n + 1) x 1 =
      if n = 0 ∧ x = 0 then 1 / 2 else 0 := by
  cases n with
  | zero =>
    simp [countableKernelPower, countableKernelComp, transition]
  | succ n =>
    rw [countableKernelPower, countableKernelComp, tsum_fintype]
    simp [transition, power_succ_into_zero]

theorem green_zero_one : kernelGreenPotentialStar transition 0 1 = 1 / 2 := by
  unfold kernelGreenPotentialStar
  simp_rw [power_succ_into_one]
  simp

theorem green_one_one : kernelGreenPotentialStar transition 1 1 = 0 := by
  unfold kernelGreenPotentialStar
  simp_rw [power_succ_into_one]
  simp

/-- A fair two-point probability space. -/
noncomputable def coinLaw : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

theorem coinLaw_apply (S : Set (Fin 2)) :
    coinLaw S = (if 0 ∈ S then 1 / 2 else 0) +
      (if 1 ∈ S then 1 / 2 else 0) := by
  simp [coinLaw, Measure.add_apply, Measure.smul_apply,
    Set.indicator_apply]

instance coinLaw_isProbabilityMeasure : IsProbabilityMeasure coinLaw := by
  constructor
  simp [coinLaw_apply, ENNReal.inv_two_add_inv_two]

/-- The two actual paths are `0,1,2,2,…` and `0,2,2,2,…`. -/
def trajectory (c : Fin 2) (n : ℕ) : Fin 3 :=
  if n = 0 then 0 else if n = 1 ∧ c = 0 then 1 else 2

@[simp] theorem trajectory_initial (c : Fin 2) : trajectory c 0 = 0 := by
  simp [trajectory]

theorem trajectory_measurable : Measurable trajectory := measurable_of_countable _

/-- After time zero each path follows a deterministic row of the kernel. -/
theorem deterministic_step (c : Fin 2) (n : ℕ) (hn : 0 < n) (y : Fin 3) :
    transition (trajectory c n) y =
      if trajectory c (n + 1) = y then 1 else 0 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => fin_cases c <;> fin_cases y <;> norm_num [trajectory, transition]
    | succ n =>
      fin_cases y <;> simp [trajectory, transition]

/-- Full finite-history Markov factorization, including zero-probability
histories. In particular dividing by a positive history mass gives exactly
the source conditional Markov transition rule. -/
theorem finite_history_next (n : ℕ) (a : Fin (n + 1) → Fin 3) (y : Fin 3) :
    coinLaw {c | (∀ i : Fin (n + 1), trajectory c i.val = a i) ∧
      trajectory c (n + 1) = y} =
    coinLaw {c | ∀ i : Fin (n + 1), trajectory c i.val = a i} *
      transition (a (Fin.last n)) y := by
  classical
  cases n with
  | zero =>
    fin_cases y <;>
      by_cases ha : a 0 = 0 <;>
      simp [coinLaw_apply, trajectory, Fin.forall_fin_one, transition,
        ha, eq_comm]
  | succ n =>
    let H : Fin 2 → Prop := fun c =>
      ∀ i : Fin (n + 1 + 1), trajectory c i.val = a i
    have atom (c : Fin 2) :
        (if H c ∧ trajectory c (n + 1 + 1) = y then (1 / 2 : ℝ≥0∞) else 0) =
        (if H c then (1 / 2 : ℝ≥0∞) else 0) *
          transition (a (Fin.last (n + 1))) y := by
      by_cases hc : H c
      · have heq := hc (Fin.last (n + 1))
        have hstep := deterministic_step c (n + 1) (by omega) y
        simp only [Fin.val_last] at heq
        rw [← heq, hstep]
        by_cases hy : trajectory c (n + 1 + 1) = y <;> simp [hc, hy]
      · simp [hc]
    rw [coinLaw_apply, coinLaw_apply, add_mul]
    have hsum := congrArg₂ (· + ·) (atom 0) (atom 1)
    by_cases h₀ : ∀ i : Fin (n + 1 + 1), trajectory 0 i.val = a i <;>
      by_cases h₁ : ∀ i : Fin (n + 1 + 1), trajectory 1 i.val = a i <;>
      by_cases hy₀ : trajectory 0 (n + 1 + 1) = y <;>
      by_cases hy₁ : trajectory 1 (n + 1 + 1) = y <;>
      simp [H, h₀, h₁, hy₀, hy₁] at hsum ⊢ <;> exact hsum

/-- Exactly the positive-history conditional transition contract in the
source definition of a Markov chain, on the explicit probability space. -/
theorem finite_history_markov_condition
    (n : ℕ) (a : Fin (n + 1) → Fin 3) (y : Fin 3)
    (hMass : coinLaw {c | ∀ i : Fin (n + 1), trajectory c i.val = a i} ≠ 0) :
    coinLaw {c | (∀ i : Fin (n + 1), trajectory c i.val = a i) ∧
      trajectory c (n + 1) = y} /
      coinLaw {c | ∀ i : Fin (n + 1), trajectory c i.val = a i} =
      transition (a (Fin.last n)) y := by
  rw [finite_history_next, mul_comm]
  exact ENNReal.mul_div_cancel_right hMass (measure_ne_top _ _)

/-- Starting at 1 or 2, the path moves to 2 and stays there. -/
def deterministicTrajectory (x : Fin 3) (n : ℕ) : Fin 3 :=
  if n = 0 then x else 2

/-- Explicit path laws for each initial state. In the only branching case,
the two trajectories each have mass one half. -/
noncomputable def pathLaw (x : Fin 3) : Measure (ℕ → Fin 3) :=
  if x = 0 then
    (1 / 2 : ℝ≥0∞) • Measure.dirac (trajectory 0) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (trajectory 1)
  else Measure.dirac (deterministicTrajectory x)

instance pathLaw_isProbabilityMeasure (x : Fin 3) : IsProbabilityMeasure (pathLaw x) := by
  constructor
  by_cases hx : x = 0 <;>
    simp [pathLaw, hx, Measure.add_apply, Measure.smul_apply,
      ENNReal.inv_two_add_inv_two]

/-- The path law at 0 is the genuine pushforward of the finite probability
space on which the full-history Markov identity was proved. -/
theorem trajectory_map_coinLaw : Measure.map trajectory coinLaw = pathLaw 0 := by
  have hm : Measurable trajectory := measurable_of_countable _
  simp only [coinLaw, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac, pathLaw, ↓reduceIte]

/-- Positive-time marginals of this genuine process agree with actual
kernel iterates at the target state 1. -/
theorem trajectory_positive_marginal_one (n : ℕ) :
    coinLaw {c | trajectory c (n + 1) = 1} =
      countableKernelPower transition (n + 1) 0 1 := by
  rw [power_succ_into_one, coinLaw_apply]
  cases n <;> simp [trajectory]

/-- The corresponding positive-time marginal on path space is the same
actual kernel iterate; this links the path and Green-potential witnesses. -/
theorem pathLaw_positive_marginal_one (n : ℕ) :
    pathLaw 0 {ω | ω (n + 1) = 1} =
      countableKernelPower transition (n + 1) 0 1 := by
  have hm : MeasurableSet {ω : ℕ → Fin 3 | ω (n + 1) = 1} := by
    simpa only [Set.preimage, Set.mem_singleton_iff] using
      (measurableSet_singleton (1 : Fin 3)).preimage (measurable_pi_apply (n + 1))
  rw [← trajectory_map_coinLaw, Measure.map_apply trajectory_measurable hm]
  exact trajectory_positive_marginal_one n

/-- An actual first-positive-hit function on every path, constructed by the
least witnessing natural number, rather than assigning a hitting mass. -/
noncomputable def firstHit (y : Fin 3) (ω : ℕ → Fin 3) : Option ℕ :=
  if h : ∃ n, 0 < n ∧ ω n = y then some (Nat.find h) else none

theorem firstHit_isFirstHitFamily : IsFirstHitFamily firstHit := by
  intro y ω
  unfold IsFirstHitTime
  dsimp only [firstHit]
  split_ifs with h
  · change 0 < Nat.find h ∧ ω (Nat.find h) = y ∧
      ∀ k, 0 < k → k < Nat.find h → ω k ≠ y
    refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
    intro k hk hkt heq
    exact Nat.find_min h hkt ⟨hk, heq⟩
  · change ∀ n, 0 < n → ω n ≠ y
    intro n hn heq
    exact h ⟨n, hn, heq⟩

/-- The source's finite-first-hit event is exactly existence of a positive
visit for this least-hit construction. -/
theorem firstHit_event_iff (y : Fin 3) (ω : ℕ → Fin 3) :
    ω ∈ firstHitAtYEvent (firstHit y) y ↔ ∃ n, 0 < n ∧ ω n = y := by
  unfold firstHitAtYEvent firstHit
  simp only [Set.mem_ofPred_eq]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; exact ⟨Nat.find h, rfl, (Nat.find_spec h).2⟩
  · simp [h]

/-- The first-hit event is a measurable event, a countable union of
positive-time coordinate events. -/
theorem firstHit_event_measurable (y : Fin 3) :
    MeasurableSet (firstHitAtYEvent (firstHit y) y) := by
  have heq : firstHitAtYEvent (firstHit y) y =
      {ω : ℕ → Fin 3 | ∃ n, 0 < n ∧ ω n = y} := by
    ext ω
    exact firstHit_event_iff y ω
  rw [heq, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : 0 < n
  · simpa only [Set.preimage, Set.mem_singleton_iff, hn, true_and] using
      (measurableSet_singleton y).preimage (measurable_pi_apply n)
  · simp only [hn, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

theorem trajectory_hits_one_iff (c : Fin 2) :
    (∃ n, 0 < n ∧ trajectory c n = 1) ↔ c = 0 := by
  constructor
  · rintro ⟨n, hn, heq⟩
    by_contra hc
    have htwo : trajectory c n = 2 := by simp [trajectory, hn.ne', hc]
    rw [htwo] at heq
    norm_num at heq
  · intro hc
    subst c
    exact ⟨1, by norm_num [trajectory]⟩

/-- The source return probability is computed from the actual first-hit
function and the actual two-atom path law. -/
theorem rho_zero_one : returnProbability pathLaw firstHit 0 1 = 1 / 2 := by
  simp [returnProbability, pathLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, firstHit_event_iff,
    trajectory_hits_one_iff]

/-- Starting at 1, there is no positive-time return to 1. -/
theorem rho_one_one : returnProbability pathLaw firstHit 1 1 = 0 := by
  have hnoreturn : ¬ ∃ n, 0 < n ∧ deterministicTrajectory 1 n = 1 := by
    rintro ⟨n, hn, heq⟩
    simp [deterministicTrajectory, hn.ne'] at heq
  simp [returnProbability, pathLaw, Measure.dirac_apply,
    firstHit_event_iff, hnoreturn]

/-- Concrete refutation of the literal source sentence at line 735.
The Green potential uses genuine kernel powers; rho uses the source
first-hit event under a genuine Markov path law. -/
theorem printed_offDiagonal_formula_false :
    returnProbability pathLaw firstHit 0 1 < 1 ∧
    kernelGreenPotentialStar transition 0 1 ≠
      returnProbability pathLaw firstHit 0 1 /
        (1 - returnProbability pathLaw firstHit 0 1) := by
  rw [rho_zero_one, green_zero_one]
  constructor
  · norm_num
  · rw [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by
      simpa only [one_div] using ENNReal.one_sub_inv_two]
    rw [ENNReal.div_self (by norm_num) (by norm_num)]
    norm_num

end ProSto.Markov.GreenPotentialOffDiagonalCounterexample
