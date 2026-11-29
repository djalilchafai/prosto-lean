import ProSto.Poisson.SourcePoissonCountingMap

/-! Source `pps-markov-faible`: actual residual waits and their entire
counting path, derived from the original arrival bracket. -/
open MeasureTheory
noncomputable section
namespace ProSto.Poisson

theorem sourcePoissonArrival_succ (w : ℕ → ℝ) (n : ℕ) :
    sourcePoissonArrival w (n+1) = sourcePoissonArrival w n + w n := by
  simp [sourcePoissonArrival, Finset.sum_range_succ]

theorem sourcePoissonArrival_strictMono (w : ℕ → ℝ) (hp : ∀ i, 0 < w i) :
    StrictMono (sourcePoissonArrival w) := by
  intro i j hij
  rw [sourcePoissonArrival_eq_old, sourcePoissonArrival_eq_old]
  exact ppsArrivalTime_strictMono (fun k => w (k-1)) (by simpa using hp) hij

/-- The source residual clock, indexed from zero. -/
def sourcePoissonResidual (w : ℕ → ℝ) (m : ℕ) (s : ℝ) : ℕ → ℝ :=
  fun j => if j = 0 then w m - (s - sourcePoissonArrival w m) else w (m+j)

/-- Positive residual arrivals equal original arrival times shifted by s. -/
theorem sourcePoissonResidual_arrival_succ (w : ℕ → ℝ) (m n : ℕ) (s : ℝ) :
    sourcePoissonArrival (sourcePoissonResidual w m s) (n+1) =
      sourcePoissonArrival w (m+n+1) - s := by
  induction n with
  | zero => simp [sourcePoissonArrival, sourcePoissonResidual, Finset.sum_range_succ]; ring
  | succ n ih =>
    rw [sourcePoissonArrival_succ, ih]
    simp only [sourcePoissonResidual, show n+1 ≠ 0 by omega, ↓reduceIte]
    conv_rhs => rw [show m + (n+1) + 1 = (m+n+1)+1 by omega, sourcePoissonArrival_succ]
    rw [show m+(n+1) = m+n+1 by omega]
    ring

/-- All path hypotheses for the residual clock follow from the count bracket. -/
theorem sourcePoissonResidual_good (w : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (m : ℕ) (hm : sourcePoissonCount w s = m) :
    (∀ i, 0 < sourcePoissonResidual w m s i) ∧
      (∀ x : ℝ, ∃ n, x < sourcePoissonArrival (sourcePoissonResidual w m s) n) := by
  have hb := (sourcePoissonCount_eq_iff_bracket w s hs hp hu m).mp hm
  constructor
  · intro i
    by_cases hi : i = 0
    · subst i
      simp only [sourcePoissonResidual, ↓reduceIte]
      rw [sourcePoissonArrival_succ] at hb
      linarith
    · simpa only [sourcePoissonResidual, hi, ↓reduceIte] using hp (m+i)
  · intro x
    obtain ⟨k, hk⟩ := hu (x+s)
    refine ⟨k+1, ?_⟩
    rw [sourcePoissonResidual_arrival_succ]
    have hle := (sourcePoissonArrival_strictMono w hp).monotone
      (show k ≤ m+k+1 by omega)
    linarith

/-- The whole shifted counting path is the path of the actual residual waits. -/
theorem sourcePoissonResidual_count_shift (w : ℕ → ℝ) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    sourcePoissonCount (sourcePoissonResidual w (sourcePoissonCount w s) s) t =
      sourcePoissonCount w (s+t) - sourcePoissonCount w s := by
  let m := sourcePoissonCount w s
  let v := sourcePoissonResidual w m s
  have hv := sourcePoissonResidual_good w s hs hp hu m rfl
  let k := sourcePoissonCount v t
  have hk := (sourcePoissonCount_eq_iff_bracket v t ht hv.1 hv.2 k).mp rfl
  have hm := (sourcePoissonCount_eq_iff_bracket w s hs hp hu m).mp rfl
  have he : sourcePoissonCount w (s+t) = m+k := by
    apply (sourcePoissonCount_eq_iff_bracket w (s+t) (by linarith) hp hu (m+k)).mpr
    constructor
    · by_cases h0 : k = 0
      · simpa only [h0, Nat.add_zero] using hm.1.trans (by linarith : s ≤ s+t)
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hb : sourcePoissonArrival w (m+k) - s ≤ t := by
          simpa only [hj, v, sourcePoissonResidual_arrival_succ, Nat.succ_eq_add_one, Nat.add_assoc] using hk.1
        linarith
    · have hb : t < sourcePoissonArrival w (m+k+1) - s := by
        simpa only [v, sourcePoissonResidual_arrival_succ] using hk.2
      linarith
  change k = sourcePoissonCount w (s+t) - m
  rw [he, Nat.add_sub_cancel_left]

end ProSto.Poisson
