import ProSto.Martingales.DoobPositiveSupermartingaleTruncation
import ProSto.Martingales.DoobStoppedProcess

/-!
# Martingale property of the drift-truncated process

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1760–1764.
The text applies Doob's stopping theorem to the martingale part `M` at
`T_R=inf{k : A_{k+1}>R}`. The existing stopping theorem in this development
is stated for natural-number-valued stopping times. This file applies it at
each finite horizon to `T_R∧N`, then identifies the stopped values up to that
horizon with `M_{n∧T_R}`. No martingale property is assumed for the stopped
process.

The source's Doob decomposition and its properties remain inputs. This
module derives only that stopping `M` at the constructed `T_R` preserves the
martingale property; the energy estimate is in
`DoobPositiveSupermartingaleStoppedL2.lean`.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The stopped martingale value for a possibly infinite `WithTop` time. -/
def doobPositiveMartingaleStoppedAt
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  M (min n (WithTop.untopD n (T ω))) ω

/-- Finite cutoff of a `WithTop ℕ` stopping time, capped at `N`. -/
private def doobPositiveStoppingCutoff
    {Ω : Type*} (T : Ω → WithTop ℕ) (N : ℕ) (ω : Ω) : ℕ :=
  min N (WithTop.untopD N (T ω))

private theorem doobPositiveStoppingCutoff_le_iff
    {Ω : Type*} (T : Ω → WithTop ℕ) (N k : ℕ) (ω : Ω) (hk : k < N) :
    doobPositiveStoppingCutoff T N ω ≤ k ↔ T ω ≤ k := by
  cases hT : T ω with
  | top => simp [doobPositiveStoppingCutoff, hT, hk]
  | coe t =>
      simp only [doobPositiveStoppingCutoff, hT, WithTop.untopD_coe]
      change min N t ≤ k ↔ (↑t : WithTop ℕ) ≤ k
      constructor
      · intro hmin
        by_cases htN : t ≤ N
        · rw [Nat.min_eq_right htN] at hmin
          exact_mod_cast hmin
        · have hNmin : N ≤ t := Nat.le_of_not_ge htN
          rw [Nat.min_eq_left hNmin] at hmin
          have hkN : N ≤ k := by exact_mod_cast hmin
          omega
      · intro htk
        have htk' : t ≤ k := by exact_mod_cast htk
        exact le_trans (Nat.min_le_right N t) htk'

private theorem doobPositiveStoppingCutoff_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime ℱ T) (N : ℕ) :
    ∀ k, MeasurableSet[ℱ k]
      {ω | doobPositiveStoppingCutoff T N ω ≤ k} := by
  intro k
  by_cases hk : k < N
  · rw [show {ω | doobPositiveStoppingCutoff T N ω ≤ k} =
        {ω | T ω ≤ k} by
          ext ω
          exact doobPositiveStoppingCutoff_le_iff T N k ω hk]
    exact hT k
  · have hAll : {ω | doobPositiveStoppingCutoff T N ω ≤ k} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_trans (Nat.min_le_left _ _) (Nat.le_of_not_gt hk)
    rw [hAll]
    exact MeasurableSet.univ

private theorem doobPositiveStoppingCutoff_agrees_below
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (N j : ℕ) (hJ : j ≤ N) (ω : Ω) :
    stoppedAt M (doobPositiveStoppingCutoff T N) j ω =
      doobPositiveMartingaleStoppedAt M T j ω := by
  cases hT : T ω with
  | top => simp [stoppedAt, doobPositiveStoppingCutoff,
      doobPositiveMartingaleStoppedAt, hT, hJ]
  | coe t =>
      simp only [stoppedAt, doobPositiveStoppingCutoff,
        doobPositiveMartingaleStoppedAt, hT, WithTop.untopD_coe]
      congr 1
      calc
        min j (min N t) = min (min j N) t := (Nat.min_assoc j N t).symm
        _ = min j t := by rw [Nat.min_eq_left hJ]

/-- For the source's predictable-drift threshold `T_R`, the process
`M_{n∧T_R}` is a martingale whenever `M` is. The proof applies the already
formalized finite-valued Doob stopping theorem to `T_R∧N` at each horizon
`N`, and identifies the values at indices `j≤N`. -/
theorem doobPositiveDriftStoppedMartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M A : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (R : ℝ)
    (hAadapted : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) :
    Martingale (fun n ω => doobPositiveMartingaleStoppedAt M
      (doobPositiveDriftTruncationTime A R) n ω) ℱ μ := by
  let T := doobPositiveDriftTruncationTime A R
  have hT : IsStoppingTime ℱ T := by
    dsimp [T]
    exact doobPositiveDriftTruncationTime_isStoppingTime ℱ A R hAadapted
  refine ⟨?_, ?_⟩
  · intro n
    let Tc := doobPositiveStoppingCutoff T n
    have hTc : ∀ k, MeasurableSet[ℱ k] {ω | Tc ω ≤ k} :=
      doobPositiveStoppingCutoff_isStoppingTime ℱ T hT n
    have hStopped : Martingale (fun j ω => stoppedAt M Tc j ω) ℱ μ :=
      stopped_martingale_of_stoppingTime μ ℱ M hM Tc hTc
    have hAdapted := hStopped.stronglyAdapted n
    change StronglyMeasurable[ℱ n] (fun ω => stoppedAt M Tc n ω) at hAdapted
    have hEq : (fun ω => stoppedAt M Tc n ω) =
        fun ω => doobPositiveMartingaleStoppedAt M T n ω := by
      funext ω
      exact doobPositiveStoppingCutoff_agrees_below M T n n le_rfl ω
    change StronglyMeasurable[ℱ n]
      (fun ω => doobPositiveMartingaleStoppedAt M T n ω)
    exact hEq ▸ hAdapted
  · intro i j hij
    let Tc := doobPositiveStoppingCutoff T j
    have hTc : ∀ k, MeasurableSet[ℱ k] {ω | Tc ω ≤ k} :=
      doobPositiveStoppingCutoff_isStoppingTime ℱ T hT j
    have hStopped : Martingale (fun q ω => stoppedAt M Tc q ω) ℱ μ :=
      stopped_martingale_of_stoppingTime μ ℱ M hM Tc hTc
    have hStep := hStopped.condExp_ae_eq hij
    have hEqI : (fun ω => stoppedAt M Tc i ω) =
        fun ω => doobPositiveMartingaleStoppedAt M T i ω := by
      funext ω
      exact doobPositiveStoppingCutoff_agrees_below M T j i hij ω
    have hEqJ : (fun ω => stoppedAt M Tc j ω) =
        fun ω => doobPositiveMartingaleStoppedAt M T j ω := by
      funext ω
      exact doobPositiveStoppingCutoff_agrees_below M T j j le_rfl ω
    rw [hEqJ] at hStep
    rw [hEqI] at hStep
    exact hStep

end ProSto.Martingales
