import ProSto.Poisson.SourcePoissonCountingMap
import Mathlib.Data.EReal.Basic

/-!
# The insurance ruin event and its actual embedded walk

Source: examen-prosto-2025-2026.tex:105–132, fourth question. Source waits
E₁,E₂,… and marks X₁,X₂,… are indexed from zero here. The fortune uses the
actual source count of the given waits. The ruin time is the extended infimum
of all nonnegative times with strictly negative fortune; an empty set gives ∞.
The supremum of the embedded walk is extended real, so unbounded paths retain
value +∞ rather than using the totalized real supremum.
-/
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

/-- The original embedded walk, including S₀=0. -/
def insuranceRuinWalk (w X : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (X i-p*w i)

/-- The actual original fortune c+pt−∑_{k≤N_t}X_k. -/
def insuranceRuinFortune (w X : ℕ → ℝ) (c p : ℝ) (t : ℝ≥0) : ℝ :=
  c+p*(t:ℝ)-∑ i ∈ Finset.range (sourcePoissonCount w t), X i

/-- Literal extended hitting infimum, with ∞ for no ruin. -/
def insuranceRuinTime (w X : ℕ → ℝ) (c p : ℝ) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, if insuranceRuinFortune w X c p t < 0 then (t : ℝ≥0∞) else ⊤

/-- The actual extended supremum of S₀,S₁,…. -/
def insuranceRuinWalkSup (w X : ℕ → ℝ) (p : ℝ) : EReal :=
  ⨆ n : ℕ, (insuranceRuinWalk w X p n : EReal)

/-- The supplied waits are exactly the source arrival differences. -/
theorem insuranceRuin_arrival_increment (w : ℕ → ℝ) (n : ℕ) :
    sourcePoissonArrival w (n+1)-sourcePoissonArrival w n = w n := by
  simp [sourcePoissonArrival, Finset.sum_range_succ]

/-- The total hitting-time encoding is literally the infimum in the question. -/
theorem insuranceRuinTime_eq_sInf (w X : ℕ → ℝ) (c p : ℝ) :
    insuranceRuinTime w X c p =
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | insuranceRuinFortune w X c p t < 0}) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    change insuranceRuinFortune w X c p t < 0 at ht
    exact iInf_le_of_le t (by simp [ht])
  · apply le_iInf
    intro t
    by_cases ht : insuranceRuinFortune w X c p t < 0
    · simp only [ht, ite_true]
      exact sInf_le ⟨t, ht, rfl⟩
    · simp [ht]

theorem insuranceRuinWalk_eq_sum_sub_arrival (w X : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    insuranceRuinWalk w X p n =
      (∑ i ∈ Finset.range n, X i)-p*sourcePoissonArrival w n := by
  simp [insuranceRuinWalk, sourcePoissonArrival, Finset.sum_sub_distrib, Finset.mul_sum]

theorem insuranceRuinTime_lt_top_iff (w X : ℕ → ℝ) (c p : ℝ) :
    insuranceRuinTime w X c p < ⊤ ↔ ∃ t : ℝ≥0, insuranceRuinFortune w X c p t < 0 := by
  rw [insuranceRuinTime, iInf_lt_iff]
  constructor
  · rintro ⟨t, ht⟩
    by_cases h : insuranceRuinFortune w X c p t < 0
    · exact ⟨t, h⟩
    · simp [h] at ht
  · rintro ⟨t, ht⟩
    exact ⟨t, by simp [ht]⟩

theorem insuranceRuinWalkSup_gt_iff (w X : ℕ → ℝ) (c p : ℝ) :
    (c : EReal) < insuranceRuinWalkSup w X p ↔ ∃ n : ℕ, c < insuranceRuinWalk w X p n := by
  simp [insuranceRuinWalkSup, lt_iSup_iff]

/-- Ruin between two jumps already occurs at the left arrival, since p≥0.
The converse evaluates the actual count exactly at the selected arrival.
No sign assumption on the marks, nor a target jump-maximum identity, is used. -/
theorem insuranceRuin_exists_time_iff_exists_walk (w X : ℕ → ℝ) (c p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    (∃ t : ℝ≥0, insuranceRuinFortune w X c p t < 0) ↔
      ∃ n : ℕ, c < insuranceRuinWalk w X p n := by
  constructor
  · rintro ⟨t, ht⟩
    let n := sourcePoissonCount w t
    have hb := (sourcePoissonCount_eq_iff_bracket w t t.property hw hu n).mp rfl
    refine ⟨n, ?_⟩
    rw [insuranceRuinWalk_eq_sum_sub_arrival]
    have hmul := mul_le_mul_of_nonneg_left hb.1 hp
    change c+p*(t:ℝ)-(∑ i ∈ Finset.range n, X i) < 0 at ht
    linarith
  · rintro ⟨n, hn⟩
    have hnonneg : 0 ≤ sourcePoissonArrival w n :=
      Finset.sum_nonneg (fun i _ => (hw i).le)
    let t : ℝ≥0 := ⟨sourcePoissonArrival w n, hnonneg⟩
    have hstep : sourcePoissonArrival w n < sourcePoissonArrival w (n+1) := by
      simp only [sourcePoissonArrival, Finset.sum_range_succ]
      linarith [hw n]
    have hcount : sourcePoissonCount w t = n :=
      (sourcePoissonCount_eq_iff_bracket w t t.property hw hu n).mpr ⟨le_rfl, hstep⟩
    refine ⟨t, ?_⟩
    rw [insuranceRuinWalk_eq_sum_sub_arrival] at hn
    simp only [insuranceRuinFortune, hcount]
    change c+p*sourcePoissonArrival w n-(∑ i ∈ Finset.range n, X i) < 0
    linarith

theorem insuranceRuin_pathwise_event (w X : ℕ → ℝ) (c p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    insuranceRuinTime w X c p < ⊤ ↔ (c : EReal) < insuranceRuinWalkSup w X p := by
  rw [insuranceRuinTime_lt_top_iff, insuranceRuinWalkSup_gt_iff]
  exact insuranceRuin_exists_time_iff_exists_walk w X c p hp hw hu

end ProSto.Poisson
