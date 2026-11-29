import ProSto.Poisson.CtmcKilledPrefixUniqueness

/-! Measurable actual marked jumps, with a cemetery mark after a missing
exit, and the proved cumulative-duration representation of finite clocks. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcEmbeddedState (S : SourceMarkovProcess Ω E) (n : ℕ) (ω : Ω) : E :=
  S.trajectory ω ((sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0)

def sourceCtmcActualMark (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : (E × ℝ) ⊕ Unit :=
  if sourceCtmcEmbeddedIndex (S.trajectory ω) n = ⊤ then Sum.inr ()
  else Sum.inl (sourceCtmcEmbeddedState S n ω,(sourceCtmcActualEmbeddedTime S A n ω).toReal)

def sourceCtmcActualMarkedPath (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ)
    (ω : Ω) (n : ℕ) : (E × ℝ) ⊕ Unit := sourceCtmcActualMark S A n ω

theorem sourceCtmcEmbeddedState_measurable (S : SourceMarkovProcess Ω E) (n : ℕ) :
    Measurable (sourceCtmcEmbeddedState S n) := by
  have hev : Measurable (fun p : (ℕ → E) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left (fun u => measurable_pi_apply u)
  exact hev.comp (S.measurable_trajectory.prodMk ((sourceCtmcEmbeddedIndex_measurable S n).untopD 0))

theorem sourceCtmcActualMark_measurable (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q,Measurable (A q)) (n : ℕ) :
    Measurable (sourceCtmcActualMark S A n) := by
  exact Measurable.ite
    ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage (sourceCtmcEmbeddedIndex_measurable S n))
    measurable_const
    (measurable_inl.comp ((sourceCtmcEmbeddedState_measurable S n).prodMk
      (ENNReal.measurable_toReal.comp (sourceCtmcActualEmbeddedTime_measurable S A hA n))))

theorem sourceCtmcActualMarkedPath_measurable (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q,Measurable (A q)) :
    Measurable (sourceCtmcActualMarkedPath S A) :=
  measurable_pi_iff.mpr (fun n => sourceCtmcActualMark_measurable S A hA n)

theorem sourceCtmcActualMark_alive_iff (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourceCtmcActualMark S A n ω ∈ Set.range Sum.inl ↔ sourceCtmcEmbeddedIndex (S.trajectory ω) n ≠ ⊤ := by
  by_cases h : sourceCtmcEmbeddedIndex (S.trajectory ω) n = ⊤ <;> simp [sourceCtmcActualMark,h]

def sourceCtmcCumulativeDurations (r : ℕ) (d : Fin r → ℝ) (j : Fin (r+1)) : ℝ :=
  ∑ k ∈ Finset.range j.val, if h : k < r then d ⟨k,h⟩ else 0

def sourceCtmcPrefixFromDurations (x : ℕ → E) (r : ℕ) (d : Fin r → ℝ) (j : Fin (r+1)) : (E × ℝ) ⊕ Unit :=
  Sum.inl (x j.val,sourceCtmcCumulativeDurations r d j)

theorem sourceCtmcPrefixFromDurations_measurable (x : ℕ → E) (r : ℕ) :
    Measurable (sourceCtmcPrefixFromDurations x r) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_inl.comp
  apply Measurable.prodMk measurable_const
  unfold sourceCtmcCumulativeDurations
  apply Finset.measurable_sum
  intro k hk
  by_cases h : k < r
  · simpa only [dite_eq_left h] using (measurable_pi_apply (⟨k,h⟩ : Fin r))
  · simp only [dite_eq_right h]
    exact measurable_const

theorem sourceCtmcFiniteJumpStateEvent_measurable (S : SourceMarkovProcess Ω E) (x : ℕ → E) (r : ℕ) :
    MeasurableSet (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r) := by
  rw [sourceCtmc_finite_state_eq_union_counts,Set.preimage_iUnion]
  exact MeasurableSet.iUnion (fun m => sourceCtmcRunAtom_measurable S x (sourceCtmcExtendRunCounts m) r)

/-- Actual absolute finite jump clocks are the cumulative actual durations. -/
theorem sourceCtmc_actual_cumulative_durations (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (ω : Ω) (r : ℕ)
    (hp : ∀ k,0 < sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω)
    (hJ : ∀ n,sourceCtmcActualJumpTime S A n ω = sourceCtmcActualEmbeddedTime S A n ω)
    (hf : sourceCtmcEmbeddedIndex (S.trajectory ω) r ≠ ⊤) (j : Fin (r+1)) :
    sourceCtmcCumulativeDurations r (sourceCtmcActualDurationVector S A r ω) j =
      (sourceCtmcActualEmbeddedTime S A j.val ω).toReal := by
  have hmono : Monotone (fun n => sourceCtmcActualJumpTime S A n ω) := by
    intro i k hik
    change sourceCtmcActualJumpTime S A i ω ≤ sourceCtmcActualJumpTime S A k ω
    rw [hJ i,hJ k]
    exact sourceCtmcEmbeddedClock_monotone (S.trajectory ω) _ hp hik
  have hfinite (k : ℕ) (hk : k ≤ r) : sourceCtmcActualJumpTime S A k ω ≠ ∞ := by
    rw [hJ k]
    apply (sourceCtmcClockAt_ne_top_iff _ _).mpr
    intro ht
    have hle := sourceCtmcEmbeddedIndex_monotone (S.trajectory ω) hk
    rw [ht] at hle
    exact hf (top_le_iff.mp hle)
  have hsum : ∀ k,k ≤ r → (∑ i ∈ Finset.range k,sourceCtmcActualHoldingDuration S A i ω) =
      (sourceCtmcActualJumpTime S A k ω).toReal := by
    intro k
    induction k with
    | zero => simp [sourceCtmcActualJumpTime,sourceCtmcContinuousJumpTimes]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ,ih (by omega)]
      unfold sourceCtmcActualHoldingDuration
      rw [ENNReal.toReal_sub_of_le (hmono (show k ≤ k+1 by omega)) (hfinite (k+1) hk)]
      ring
  rw [← hJ j.val,← hsum j.val (by omega)]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [sourceCtmcCumulativeDurations,sourceCtmcActualDurationVector,
    dite_eq_left (show k < r by have := Finset.mem_range.mp hk; omega)]

end ProSto.Poisson
