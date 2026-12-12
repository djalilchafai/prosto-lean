import Mathlib.Probability.Process.Stopping

/-!
# Predictable-drift truncation in the positive-supermartingale proof

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, around lines
1750–1762. Given an increasing predictable drift `A` with `A₀=0`, this file
constructs the first index `T_R` for which `A_{n+1}>R`, proves it is a
stopping time, and obtains `A_{n∧T_R}≤R`. It also records the resulting
stopped decomposition and the pathwise bound `|M_{n∧T_R}|≤1+R` under the
source's explicit decomposition and `[0,1]` bounds on `Y`.

The Doob decomposition and its hypotheses (adaptation/predictability,
monotonicity, and pathwise bounds) are inputs here. This module does not prove
them from the original positive supermartingale, nor does it establish the
stopped-process martingale property or the later energy estimate.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- First index whose *next* drift value exceeds the truncation level; `⊤`
means that no such index exists. -/
noncomputable def doobPositiveDriftTruncationTime
    {Ω : Type*} (A : ℕ → Ω → ℝ) (R : ℝ) (ω : Ω) : WithTop ℕ := by
  classical
  exact if h : ∃ k, R < A (k + 1) ω then (Nat.find h : WithTop ℕ) else ⊤

/-- The sublevel event for the first drift crossing is the finite union of
crossing events through the current time. -/
theorem doobPositiveDriftTruncationTime_le_iff
    {Ω : Type*} (A : ℕ → Ω → ℝ) (R : ℝ) (n : ℕ) (ω : Ω) :
    doobPositiveDriftTruncationTime A R ω ≤ n ↔
      ∃ k ∈ Finset.range (n + 1), R < A (k + 1) ω := by
  classical
  unfold doobPositiveDriftTruncationTime
  by_cases hex : ∃ k, R < A (k + 1) ω
  · simp only [dite_eq_left hex]
    constructor
    · intro hle
      have hle' : Nat.find hex ≤ n := by exact_mod_cast hle
      refine ⟨Nat.find hex, Finset.mem_range.mpr (Nat.lt_succ_of_le hle'),
        Nat.find_spec hex⟩
    · rintro ⟨k, hk, hcross⟩
      have hfind : Nat.find hex ≤ k := Nat.find_min' hex hcross
      exact_mod_cast (le_trans hfind (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  · rw [dite_eq_right hex]
    constructor
    · intro htop
      simp at htop
    · rintro ⟨k, hk, hcross⟩
      exact (hex ⟨k, hcross⟩).elim

/-- The first crossing of the predictable drift is a stopping time when
`A_{n+1}` is measurable at time `n`. -/
theorem doobPositiveDriftTruncationTime_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (A : ℕ → Ω → ℝ) (R : ℝ)
    (hAadapted : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) :
    IsStoppingTime ℱ (doobPositiveDriftTruncationTime A R) := by
  classical
  intro n
  change MeasurableSet[ℱ n] {ω | doobPositiveDriftTruncationTime A R ω ≤ n}
  rw [show {ω | doobPositiveDriftTruncationTime A R ω ≤ n} =
      ⋃ k ∈ Finset.range (n + 1), {ω | R < A (k + 1) ω} by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
        simpa [Finset.mem_range] using
          (doobPositiveDriftTruncationTime_le_iff A R n ω)]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hAk : MeasurableSet[ℱ k] {ω | R < A (k + 1) ω} := by
    exact measurableSet_Ioi.preimage (hAadapted k).measurable
  exact ℱ.mono hkn _ hAk

/-- The stopped drift uses the usual discrete index `n ∧ T`, with `T=∞`
interpreted as no stopping before `n`. -/
def doobPositiveDriftStoppedAt
    {Ω : Type*} (A : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  A (min n (WithTop.untopD n (T ω))) ω

/-- At every stopped index, the predictable increasing drift remains below
the threshold. The one-step shift in the definition of `T_R` is essential. -/
theorem doobPositiveDriftStoppedAt_le
    {Ω : Type*} (A : ℕ → Ω → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hA0 : ∀ ω, A 0 ω = 0)
    (n : ℕ) (ω : Ω) :
    doobPositiveDriftStoppedAt A (doobPositiveDriftTruncationTime A R) n ω ≤ R := by
  classical
  let T := doobPositiveDriftTruncationTime A R ω
  let m := min n (T.untopD n)
  have hmT : (m : WithTop ℕ) ≤ T := by
    dsimp [m, T]
    cases hT : doobPositiveDriftTruncationTime A R ω with
    | top => simp
    | coe t =>
        change (↑(min n t) : WithTop ℕ) ≤ ↑t
        exact_mod_cast Nat.min_le_right n t
  have hNoCross (j : ℕ) (hj : (j : WithTop ℕ) < T) :
      ¬ R < A (j + 1) ω := by
    intro hcross
    have hle := (doobPositiveDriftTruncationTime_le_iff A R j ω).2
      ⟨j, Finset.mem_range.mpr (by omega), hcross⟩
    exact (not_lt_of_ge hle) hj
  change A m ω ≤ R
  dsimp [m]
  by_cases hm0 : min n (T.untopD n) = 0
  · rw [hm0, hA0]
    exact hR
  · obtain ⟨j, hEq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hEq]
    have hjT : (j : WithTop ℕ) < T := by
      have hsucc_le : ((j + 1 : ℕ) : WithTop ℕ) ≤ T := by
        change (↑(min n (WithTop.untopD n T)) : WithTop ℕ) ≤ T at hmT
        rw [hEq] at hmT
        simpa using hmT
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hsucc_le
    have hnot := hNoCross j hjT
    exact le_of_not_gt hnot

/-- Stopping the source decomposition at `n∧T_R` preserves its algebraic
identity. -/
theorem doobPositiveStoppedDecomposition
    {Ω : Type*} (Y M A : ℕ → Ω → ℝ) (R : ℝ) (n : ℕ) (ω : Ω)
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω) :
    Y (min n (WithTop.untopD n (doobPositiveDriftTruncationTime A R ω))) ω =
      Y 0 ω + M (min n (WithTop.untopD n (doobPositiveDriftTruncationTime A R ω))) ω +
        A (min n (WithTop.untopD n (doobPositiveDriftTruncationTime A R ω))) ω :=
  hDecomp _ ω

/-- The source's pathwise bound on the stopped martingale component, assuming
the Doob decomposition, `0≤Y≤1`, and the monotone drift contract. -/
theorem doobPositiveStoppedMartingale_abs_le
    {Ω : Type*} (Y M A : ℕ → Ω → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYrange : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ 1)
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ k ω, A k ω ≤ A (k + 1) ω)
    (n : ℕ) (ω : Ω) :
    |M (min n (WithTop.untopD n (doobPositiveDriftTruncationTime A R ω))) ω| ≤ 1 + R := by
  let m := min n (WithTop.untopD n (doobPositiveDriftTruncationTime A R ω))
  have hAupper : A m ω ≤ R := by
    simpa [m, doobPositiveDriftStoppedAt] using
      doobPositiveDriftStoppedAt_le A R hR hA0 n ω
  have hmono : ∀ k, A 0 ω ≤ A k ω := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (hAmono k ω)
  have hAlower : 0 ≤ A m ω := by
    rw [hA0 ω] at hmono
    exact hmono m
  have hY := hYrange m ω
  have hY0 := hYrange 0 ω
  have hMidentity : M m ω = Y m ω - Y 0 ω - A m ω := by
    have := hDecomp m ω
    linarith
  rw [hMidentity]
  rw [abs_le]
  constructor <;> linarith

end ProSto.Martingales
