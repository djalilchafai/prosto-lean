import ProSto.Poisson.SourcePoissonCanonicalClock

/-! Actual backward and forward recurrence times for ch-poisson.tex:1102–1187.
The zero-indexed waits give T_n as the sum of the first n coordinates. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

def poissonBusBackward (t : ℝ) (w : ℕ → ℝ) : ℝ :=
  t-sourcePoissonArrival w (sourcePoissonCount w t)

def poissonBusForward (t : ℝ) (w : ℕ → ℝ) : ℝ :=
  sourcePoissonArrival w (sourcePoissonCount w t+1)-t

def poissonBusIntervalLength (t : ℝ) (w : ℕ → ℝ) : ℝ :=
  sourcePoissonArrival w (sourcePoissonCount w t+1)-
    sourcePoissonArrival w (sourcePoissonCount w t)

theorem poissonBus_selected_arrival_measurable (t : ℝ) (k : ℕ) :
    Measurable (fun w => sourcePoissonArrival w (sourcePoissonCount w t+k)) := by
  have hm : Measurable (fun p : (ℕ → ℝ) × ℕ => sourcePoissonArrival p.1 p.2) :=
    measurable_from_prod_countable_left (fun n => measurable_sourcePoissonArrival n)
  exact hm.comp (measurable_id.prodMk ((measurable_sourcePoissonCount t).add_const k))

theorem poissonBus_backward_measurable (t : ℝ) : Measurable (poissonBusBackward t) := by
  have h0 := poissonBus_selected_arrival_measurable t 0
  simp only [add_zero] at h0
  exact measurable_const.sub h0

theorem poissonBus_forward_measurable (t : ℝ) : Measurable (poissonBusForward t) :=
  (poissonBus_selected_arrival_measurable t 1).sub_const t

theorem poissonBus_length_measurable (t : ℝ) : Measurable (poissonBusIntervalLength t) :=
  (poissonBus_selected_arrival_measurable t 1).sub
    (by
      have h0 := poissonBus_selected_arrival_measurable t 0
      simp only [add_zero] at h0
      exact h0)

theorem poissonBus_length_eq_sum (t : ℝ) (w : ℕ → ℝ) :
    poissonBusIntervalLength t w=poissonBusBackward t w+poissonBusForward t w := by
  unfold poissonBusIntervalLength poissonBusBackward poissonBusForward
  ring

theorem poissonBus_length_eq_selected_wait (t : ℝ) (w : ℕ → ℝ) :
    poissonBusIntervalLength t w=w (sourcePoissonCount w t) := by
  unfold poissonBusIntervalLength
  rw [sourcePoissonArrival_succ]
  ring

theorem poissonBus_clock_bounds (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    0 ≤ poissonBusBackward t w ∧ poissonBusBackward t w ≤ t ∧ 0 < poissonBusForward t w := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu _).mp rfl
  have hsum : 0 ≤ sourcePoissonArrival w (sourcePoissonCount w t) :=
    Finset.sum_nonneg (fun i _ => (hp i).le)
  dsimp [poissonBusBackward,poissonBusForward]
  constructor
  · linarith
  · constructor <;> linarith

/-- Literal source event identity, valid also at u=t and v=0. The use of
U≥u is essential when t−u itself is an arrival time. -/
theorem poissonBus_joint_event (w : ℕ → ℝ) (t u v : ℝ)
    (hu0 : 0 ≤ u) (hut : u ≤ t) (hv : 0 ≤ v)
    (hp : ∀ i, 0 < w i) (hdiv : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    (u ≤ poissonBusBackward t w ∧ v < poissonBusForward t w) ↔
      sourcePoissonCount w (t+v)-sourcePoissonCount w (t-u)=0 := by
  have ht : 0 ≤ t := hu0.trans hut
  have hm := sourcePoissonCount_mono w (t-u) t (by linarith) (by linarith) hp hdiv
  have hn := sourcePoissonCount_mono w t (t+v) ht (by linarith) hp hdiv
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hdiv _).mp rfl
  constructor
  · rintro ⟨hU,hV⟩
    have hleft : sourcePoissonCount w (t-u)=sourcePoissonCount w t := by
      apply (sourcePoissonCount_eq_iff_bracket w (t-u) (by linarith) hp hdiv _).mpr
      dsimp [poissonBusBackward] at hU
      constructor <;> linarith
    have hright : sourcePoissonCount w (t+v)=sourcePoissonCount w t := by
      apply (sourcePoissonCount_eq_iff_bracket w (t+v) (by linarith) hp hdiv _).mpr
      dsimp [poissonBusForward] at hV
      constructor <;> linarith
    rw [hleft,hright,Nat.sub_self]
  · intro hzero
    have he : sourcePoissonCount w (t-u)=sourcePoissonCount w t ∧
        sourcePoissonCount w (t+v)=sourcePoissonCount w t := by omega
    have hl := (sourcePoissonCount_eq_iff_bracket w (t-u) (by linarith) hp hdiv _).mp he.1
    have hr := (sourcePoissonCount_eq_iff_bracket w (t+v) (by linarith) hp hdiv _).mp he.2
    dsimp [poissonBusBackward,poissonBusForward]
    constructor <;> linarith [hl.1,hr.2]

theorem poissonBus_forward_eq_residual (t : ℝ≥0) (w : ℕ → ℝ) :
    poissonBusForward t w=sourcePoissonResidualAt t w 0 := by
  simp [poissonBusForward,sourcePoissonResidualAt,sourcePoissonResidual,
    sourcePoissonArrival_succ] <;> ring

theorem poissonBus_at_zero (w : ℕ → ℝ) (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    poissonBusBackward 0 w=0 ∧ poissonBusForward 0 w=w 0 ∧
      poissonBusIntervalLength 0 w=w 0 := by
  have hc : sourcePoissonCount w 0=0 := by
    apply (sourcePoissonCount_eq_iff_bracket w 0 le_rfl hp hu 0).mpr
    simpa [sourcePoissonArrival] using hp 0
  simp [poissonBusBackward,poissonBusForward,poissonBusIntervalLength,hc,sourcePoissonArrival]

end ProSto.Poisson
