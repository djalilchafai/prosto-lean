import ProSto.Poisson.CtmcActualEmbeddedClock
import ProSto.Poisson.SourcePoissonNaturalPast

/-! Actual first-change identification in `carac-L`: the infimum-defined
continuous jump times are the original global-step arrivals at U_n. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

def sourceCtmcClockPath {E : Type*} (z : ℕ → E) (w : ℕ → ℝ) (t : ℝ≥0) : E :=
  z (sourcePoissonCount w t)

theorem sourceCtmcArrival_nonneg (w : ℕ → ℝ) (hp : ∀ k,0 < w k) (u : ℕ) :
    0 ≤ sourcePoissonArrival w u := by
  have h := (sourcePoissonArrival_strictMono w hp).monotone (Nat.zero_le u)
  simpa [sourcePoissonArrival] using h

def sourceCtmcArrivalNN (w : ℕ → ℝ) (hp : ∀ k,0 < w k) (u : ℕ) : ℝ≥0 :=
  ⟨sourcePoissonArrival w u,sourceCtmcArrival_nonneg w hp u⟩

theorem sourceCtmcClockAt_eq_arrivalNN (w : ℕ → ℝ) (hp : ∀ k,0 < w k) (u : ℕ) :
    sourceCtmcClockAt w (u : WithTop ℕ)=(sourceCtmcArrivalNN w hp u : ℝ≥0∞) := by
  change ENNReal.ofReal (sourceCtmcArrivalNN w hp u : ℝ)=(sourceCtmcArrivalNN w hp u : ℝ≥0∞)
  exact ENNReal.ofReal_coe_nnreal

theorem sourceCtmcCount_threshold (w : ℕ → ℝ) (hp : ∀ k,0 < w k)
    (hu : ∀ x : ℝ,∃ n,x < sourcePoissonArrival w n) (u : ℕ) (t : ℝ≥0) :
    sourcePoissonArrival w u ≤ (t : ℝ) ↔ u ≤ sourcePoissonCount w t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hp hu _).mp rfl
  have hm := (sourcePoissonArrival_strictMono w hp).monotone
  constructor
  · intro h
    by_contra hn
    have hle : sourcePoissonCount w t+1 ≤ u := by omega
    exact (hb.2.trans_le ((hm hle).trans h)).false
  · exact fun h => (hm h).trans hb.1

theorem sourceCtmcClockPath_at_arrival {E : Type*} (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k,0 < w k) (hu : ∀ x : ℝ,∃ n,x < sourcePoissonArrival w n) (u : ℕ) :
    sourceCtmcClockPath z w (sourceCtmcArrivalNN w hp u)=z u := by
  change z (sourcePoissonCount w (sourcePoissonArrival w u))=z u
  rw [sourcePoissonCount_at_arrival w hp hu u]

theorem sourceCtmcClockPath_constant_before_next {E : Type*} (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k,0 < w k) (hu : ∀ x : ℝ,∃ n,x < sourcePoissonArrival w n)
    (n u : ℕ) (hU : sourceCtmcEmbeddedIndex z n=(u : WithTop ℕ)) (t : ℝ≥0)
    (hstart : sourcePoissonArrival w u ≤ (t : ℝ))
    (hbefore : (t : ℝ≥0∞) < sourceCtmcEmbeddedClock z w (n+1)) :
    sourceCtmcClockPath z w t=z u := by
  have hlo := (sourceCtmcCount_threshold w hp hu u t).mp hstart
  have hhi : (sourcePoissonCount w t : WithTop ℕ) < sourceCtmcEmbeddedIndex z (n+1) := by
    cases hv : sourceCtmcEmbeddedIndex z (n+1) with
    | top => exact WithTop.coe_lt_top _
    | coe v =>
      refine WithTop.coe_lt_coe.mpr (show sourcePoissonCount w t < v from ?_)
      by_contra hn
      have ht := (sourceCtmcCount_threshold w hp hu v t).mpr (show v ≤ sourcePoissonCount w t by omega)
      have hbad : sourceCtmcEmbeddedClock z w (n+1) ≤ (t : ℝ≥0∞) := by
        change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z (n+1)) ≤ _
        rw [hv]
        exact (ENNReal.ofReal_le_ofReal ht).trans_eq ENNReal.ofReal_coe_nnreal
      exact hbefore.not_ge hbad
  exact sourceCtmcEmbeddedIndex_constant_before_next z n u _ hU hlo hhi

/-- Infimum over the exact source strict-future change set; empty means infinity. -/
def sourceCtmcFirstContinuousChange {E : Type*} (p : ℝ≥0 → E) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 | s < (t : ℝ≥0∞) ∧ p t ≠ p s.toNNReal}, (t.val : ℝ≥0∞)

theorem sourceCtmcFirstContinuousChange_top {E : Type*} (p : ℝ≥0 → E) :
    sourceCtmcFirstContinuousChange p ∞=∞ := by
  apply le_antisymm le_top
  apply le_iInf
  intro t
  exact ((not_lt_of_ge (le_top : (t.val : ℝ≥0∞) ≤ ∞)) t.prop.1).elim

theorem sourceCtmcFirstContinuousChange_at_embedded {E : Type*} (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k,0 < w k) (hu : ∀ x : ℝ,∃ n,x < sourcePoissonArrival w n)
    (n u : ℕ) (hU : sourceCtmcEmbeddedIndex z n=(u : WithTop ℕ)) :
    sourceCtmcFirstContinuousChange (sourceCtmcClockPath z w) (sourceCtmcEmbeddedClock z w n)=
      sourceCtmcEmbeddedClock z w (n+1) := by
  let tu := sourceCtmcArrivalNN w hp u
  have hs : sourceCtmcEmbeddedClock z w n=(tu : ℝ≥0∞) := by
    change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n)=_
    rw [hU]
    exact sourceCtmcClockAt_eq_arrivalNN w hp u
  have hx : sourceCtmcClockPath z w (sourceCtmcEmbeddedClock z w n).toNNReal=z u := by
    rw [hs,ENNReal.toNNReal_coe]
    exact sourceCtmcClockPath_at_arrival z w hp hu u
  apply le_antisymm
  · cases hv : sourceCtmcEmbeddedIndex z (n+1) with
    | top => simp [sourceCtmcEmbeddedClock,hv,sourceCtmcClockAt]
    | coe v =>
      let tv := sourceCtmcArrivalNN w hp v
      have ht : sourceCtmcEmbeddedClock z w (n+1)=(tv : ℝ≥0∞) := by
        change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z (n+1))=_
        rw [hv]
        exact sourceCtmcClockAt_eq_arrivalNN w hp v
      have hmem : sourceCtmcEmbeddedClock z w n < (tv : ℝ≥0∞) ∧
          sourceCtmcClockPath z w tv ≠ sourceCtmcClockPath z w (sourceCtmcEmbeddedClock z w n).toNNReal := by
        constructor
        · rw [hs]
          apply ENNReal.coe_lt_coe.mpr
          exact (sourcePoissonArrival_strictMono w hp)
            (sourceCtmcEmbeddedIndex_strict_of_finite_next z n u v hU hv)
        · rw [hx,sourceCtmcClockPath_at_arrival z w hp hu v]
          exact sourceCtmcEmbeddedIndex_next_state_ne z n u v hU hv
      rw [ht]
      exact iInf_le_of_le ⟨tv,hmem⟩ le_rfl
  · apply le_iInf
    intro t
    by_contra hn
    have ht : (t.val : ℝ≥0∞) < sourceCtmcEmbeddedClock z w (n+1) := lt_of_not_ge hn
    have hstart : sourcePoissonArrival w u ≤ (t.val : ℝ) := by
      have h : sourceCtmcEmbeddedClock z w n < (t.val : ℝ≥0∞) := t.prop.1
      have h : (tu : ℝ≥0∞) < (t.val : ℝ≥0∞) := hs ▸ h
      exact (ENNReal.coe_lt_coe.mp h).le
    have hconst := sourceCtmcClockPath_constant_before_next z w hp hu n u hU t.val hstart ht
    exact t.prop.2 (hconst.trans hx.symm)

def sourceCtmcContinuousJumpTimes {E : Type*} (p : ℝ≥0 → E) : ℕ → ℝ≥0∞
  | 0 => 0
  | n+1 => sourceCtmcFirstContinuousChange p (sourceCtmcContinuousJumpTimes p n)

theorem sourceCtmcContinuousJumpTimes_eq_embedded {E : Type*} (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k,0 < w k) (hu : ∀ x : ℝ,∃ n,x < sourcePoissonArrival w n) :
    sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z w)=sourceCtmcEmbeddedClock z w := by
  funext n
  induction n with
  | zero => simp [sourceCtmcContinuousJumpTimes]
  | succ n ih =>
    rw [sourceCtmcContinuousJumpTimes,ih]
    cases hU : sourceCtmcEmbeddedIndex z n with
    | top =>
      have hn := sourceCtmcEmbeddedIndex_monotone z (show n ≤ n+1 by omega)
      rw [hU] at hn
      have hnext : sourceCtmcEmbeddedIndex z (n+1)=⊤ := top_le_iff.mp hn
      simp [sourceCtmcEmbeddedClock,hU,hnext,sourceCtmcClockAt,sourceCtmcFirstContinuousChange_top]
    | coe u => exact sourceCtmcFirstContinuousChange_at_embedded z w hp hu n u hU

end ProSto.Poisson
