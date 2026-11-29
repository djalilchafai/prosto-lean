import ProSto.Brownian.SimpleWalkReflectionOriginalSpace

/-! D17 actual infinite iid integer simple-walk model and terminal-atom
boundary. The naive Brownian doubled-tail formula is not the discrete formula;
this is not a claim that the English extension prose is itself false. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian.SimpleWalkReflection.Actual
abbrev Sample := ℕ → ℤ

def P : Measure Sample := Measure.infinitePi (fun _ : ℕ => incrementLaw)
instance : IsProbabilityMeasure P := by unfold P;infer_instance

def walk (c : ℤ) (n : ℕ) (ω : Sample) : ℤ := c+∑ i ∈ Finset.range n, ω i

@[simp] theorem walk_zero (c : ℤ) (ω : Sample) : walk c 0 ω=c := by simp [walk]

theorem walk_measurable (c : ℤ) (n : ℕ) : Measurable (walk c n) := by
  unfold walk
  fun_prop

theorem walk_increment (c : ℤ) (n : ℕ) (ω : Sample) : increments (walk c) n ω=ω n := by
  simp [increments,walk,Finset.sum_range_succ]

theorem walk_independent (c : ℤ) : iIndepFun (increments (walk c)) P := by
  have he : increments (walk c)=(fun n ω => ω n) := by
    funext n ω
    exact walk_increment c n ω
  rw [he]
  exact iIndepFun_infinitePi (P := fun _ : ℕ => incrementLaw) (X := fun _ : ℕ => id)
    (fun _ => measurable_id)

theorem walk_increment_law (c : ℤ) (n : ℕ) : HasLaw (increments (walk c) n) incrementLaw P := by
  have he : increments (walk c) n=(fun ω : Sample => ω n) := funext (walk_increment c n)
  rw [he]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => incrementLaw) n).hasLaw

theorem walk_time_one_law : HasLaw (walk 0 1) incrementLaw P := by
  convert walk_increment_law 0 0 using 1
  funext ω
  simp [increments,walk]

theorem terminal_ge_one : P {ω | (1 : ℤ) ≤ walk 0 1 ω}=(1/2 : ℝ≥0∞) := by
  rw [walk_time_one_law.measure_eq (show MeasurableSet {z : ℤ | 1 ≤ z} from MeasurableSet.of_discrete)]
  norm_num [incrementLaw]

theorem terminal_gt_one : P {ω | (1 : ℤ)<walk 0 1 ω}=0 := by
  rw [walk_time_one_law.measure_eq (show MeasurableSet {z : ℤ | 1<z} from MeasurableSet.of_discrete)]
  norm_num [incrementLaw]

theorem maximum_ge_one : P {ω | (1 : ℤ) ≤ pathMaximum (walk 0) 1 ω}=(1/2 : ℝ≥0∞) := by
  have h0 : walk 0 0 =ᵐ[P] 0 := Filter.Eventually.of_forall (walk_zero 0)
  have hh := original_reflection P (walk 0) h0 (walk_independent 0) (walk_increment_law 0) 1 1 (by norm_num)
  simpa only [terminal_ge_one,terminal_gt_one,add_zero] using hh

/-- A genuine iid walk shows why the Brownian doubled-tail formula cannot
be used unchanged in the atomic discrete setting. -/
theorem brownian_doubled_tail_does_not_transfer :
    P {ω | (1 : ℤ) ≤ pathMaximum (walk 0) 1 ω}≠2*P {ω | (1 : ℤ) ≤ walk 0 1 ω} := by
  rw [maximum_ge_one,terminal_ge_one]
  intro he
  have hh := congrArg ENNReal.toReal he
  norm_num [ENNReal.toReal_mul] at hh

theorem source_model :
    (∀ n, Measurable (walk 0 n)) ∧ (∀ ω, walk 0 0 ω=0) ∧
    iIndepFun (increments (walk 0)) P ∧
    (∀ n, HasLaw (increments (walk 0) n) incrementLaw P) ∧
    P {ω | (1 : ℤ) ≤ pathMaximum (walk 0) 1 ω}=(1/2 : ℝ≥0∞) ∧
    P {ω | (1 : ℤ) ≤ walk 0 1 ω}=(1/2 : ℝ≥0∞) ∧
    P {ω | (1 : ℤ)<walk 0 1 ω}=0 ∧
    P {ω | (1 : ℤ) ≤ pathMaximum (walk 0) 1 ω}≠2*P {ω | (1 : ℤ) ≤ walk 0 1 ω} :=
  ⟨walk_measurable 0,walk_zero 0,walk_independent 0,walk_increment_law 0,
    maximum_ge_one,terminal_ge_one,terminal_gt_one,brownian_doubled_tail_does_not_transfer⟩
end ProSto.Brownian.SimpleWalkReflection.Actual
