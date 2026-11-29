import ProSto.Markov.FiniteSetObservedTraceMeanReturn

/-! `critrecpos`: actual inter-return durations sum to the original elapsed
time. A positive return of the observed trace supplies a positive original
visit, so its accumulated excursion length bounds the original first return.
No excursion-sum or original-return comparison is a premise. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Pointwise infinity-preserving meaning of the source return-time count. -/
theorem returnTimeCount_eq_optionNatToENNReal_path {Ω : Type*}
    (T : Ω → Option ℕ) (ω : Ω) : returnTimeCount T ω=optionNatToENNReal (T ω) := by
  cases ht : T ω with
  | none => simp [returnTimeCount,beforeReturnTime,ht,optionNatToENNReal]
  | some t =>
    change (∑' n : ℕ,if beforeReturnTime T n ω then (1 : ℝ≥0∞) else 0)=(t : ℝ≥0∞)
    simp only [beforeReturnTime,ht]
    calc
      (∑' n : ℕ,if n<t then (1 : ℝ≥0∞) else 0)=
          ∑' n : ℕ,(Finset.range t : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) n := by
        apply tsum_congr
        intro n
        simp [Set.indicator]
      _=∑ n∈Finset.range t,(1 : ℝ≥0∞) := (sum_eq_tsum_indicator _ _).symm
      _=t := by simp

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The actual positive F-return duration seen from the kth original return. -/
def actualFiniteSetExcursionDuration (F : Set E) (root : F) (k : ℕ) (ω : ℕ → E) : ℝ≥0∞ :=
  returnTimeCount (actualFirstPositiveSetHit F)
    (constructCmRandomTimeShift (actualSuccessiveSetReturnTime F k) root.val ω)

/-- The accumulation up to a finite observed trace return bounds the actual
original first positive return, with every duration derived from the path. -/
theorem actualFirstReturn_le_trace_excursion_sum (F : Set E) (root : F) (ω : ℕ → E)
    (hgood : ∀ k,∃ t,actualSuccessiveSetReturn F k ω=some t ∧ ω t∈F)
    (hS : ∃ s,actualFiniteSetTraceFirstReturn F root ω=some s) :
    optionNatToENNReal (actualFirstReturn root.val ω)≤
      ∑' k : ℕ,if beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω then
        actualFiniteSetExcursionDuration F root k ω else 0 := by
  choose c hc using hgood
  have hc0 : c 0=0 := Option.some.inj ((hc 0).1.symm.trans (actualSuccessiveSetReturn_zero F ω))
  have hstep (k : ℕ) : (c (k+1) : ℝ≥0∞)=(c k : ℝ≥0∞)+actualFiniteSetExcursionDuration F root k ω := by
    have he := actualSuccessiveSetReturn_step F k (c k) ω (hc k).1
    have hshift : constructCmRandomTimeShift (actualSuccessiveSetReturnTime F k) root.val ω=
        fun i => ω (c k+i) := by
      funext i
      simp [constructCmRandomTimeShift,actualSuccessiveSetReturnTime,(hc k).1]
    cases hu : actualFirstPositiveSetHit F (fun i => ω (c k+i)) with
    | none =>
      rw [hu] at he
      simp only [Option.map_none] at he
      rw [(hc (k+1)).1] at he
      contradiction
    | some u =>
      rw [hu] at he
      have hcu : c (k+1)=c k+u := Option.some.inj ((hc (k+1)).1.symm.trans he)
      have hU : actualFiniteSetExcursionDuration F root k ω=(u : ℝ≥0∞) := by
        unfold actualFiniteSetExcursionDuration
        rw [returnTimeCount_eq_optionNatToENNReal_path,hshift,hu]
        rfl
      rw [hcu,hU,Nat.cast_add]
  have hsum (n : ℕ) : (∑ k∈Finset.range n,actualFiniteSetExcursionDuration F root k ω)=(c n : ℝ≥0∞) := by
    induction n with
    | zero => simp [hc0]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      exact (hstep n).symm
  obtain ⟨s,hs⟩ := hS
  have hs' : actualFirstReturn root (actualFiniteSetTraceInF F root ω)=some s := hs
  have hfirst := actualFirstReturn_isFirstHitFamily root (actualFiniteSetTraceInF F root ω)
  simp only [IsFirstHitTime,hs'] at hfirst
  have hcsPos : 0<c s := (actualSuccessiveSetReturn_endpoint F s (c s) ω hfirst.1 (hc s).1).1
  have hstate : ω (c s)=root.val := congrArg Subtype.val
    ((actualFiniteSetTraceInF_of_finite F root ω s (c s) (hc s).1 (hc s).2).symm.trans hfirst.2.1)
  have hbound : optionNatToENNReal (actualFirstReturn root.val ω)≤(c s : ℝ≥0∞) := by
    obtain ⟨t,ht⟩ := (actualFirstReturn_isSome_iff root.val ω).mpr ⟨c s,hcsPos,hstate⟩
    have hf := actualFirstReturn_isFirstHitFamily root.val ω
    simp only [IsFirstHitTime,ht] at hf
    have htle : t≤c s := by
      by_contra hn
      exact hf.2.2 (c s) hcsPos (by omega) hstate
    simpa only [ht,optionNatToENNReal] using (Nat.cast_le.mpr htle : (t : ℝ≥0∞)≤c s)
  have he : (∑' k : ℕ,if beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω then
      actualFiniteSetExcursionDuration F root k ω else 0)=
      ∑ k∈Finset.range s,actualFiniteSetExcursionDuration F root k ω := by
    calc
      _=∑' k : ℕ,(Finset.range s : Set ℕ).indicator
          (fun k => actualFiniteSetExcursionDuration F root k ω) k := by
        apply tsum_congr
        intro k
        simp [beforeReturnTime,hs,Set.indicator]
      _=_ := (sum_eq_tsum_indicator _ _).symm
  rw [he,hsum]
  exact hbound

end ProSto.Markov
