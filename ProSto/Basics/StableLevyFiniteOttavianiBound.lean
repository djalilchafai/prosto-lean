import ProSto.Basics.StableLevyFirstExitEvents
import ProSto.Basics.StableLevyDisjointDefectMaximalBound

/-! Moment-free finite Ottaviani estimate for actual independent real
increments, derived by first-exit partition and future/past independence.
The future-tail interface is discharged from stable laws in applications. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Martingales

theorem stableLevy_finite_ottaviani_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (N : ℕ) (A R δ : ℝ)
    (htail : ∀ j, j ≤ N → P.real {ω | R < |∑ i ∈ Finset.Ico j N, X i ω|} ≤ δ) :
    (1-δ)*P.real {ω | ∃ j, j ≤ N ∧ A+R < |stableLevyPartialSum X j ω|} ≤
      P.real {ω | A < |stableLevyPartialSum X N ω|} := by
  let E := fun j : Fin (N+1) => stableLevyFirstExitEvent X (A+R) j.val
  let C := fun j : Fin (N+1) => {ω | R < |∑ i ∈ Finset.Ico j.val N, X i ω|}
  have hE (j : Fin (N+1)) : MeasurableSet (E j) :=
    (simpleWalkIncrementFiltration X hm).le j.val _ (stableLevyFirstExitEvent_measurable X hm (A+R) j.val)
  have hC (j : Fin (N+1)) : MeasurableSet (C j) :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ (fun i _ => hm i)).abs
  have hInd (j : Fin (N+1)) : IndepSet (E j) (C j) P := by
    let Y : Ω → ℝ := fun ω => ∑ i ∈ Finset.Ico j.val N, X i ω
    have hY : Measurable[(borel ℝ).comap Y] Y := by
      have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
      rw [hb]
      exact comap_measurable Y
    have hCs : MeasurableSet[(borel ℝ).comap Y] (C j) := by
      letI : MeasurableSpace Ω := (borel ℝ).comap Y
      exact measurableSet_lt measurable_const hY.abs
    have hd := stableLevy_future_sum_independent_history P X hm hi j.val N
    exact (hd.indepSet_of_measurableSet hCs (stableLevyFirstExitEvent_measurable X hm (A+R) j.val)).symm
  have hb := stableLevy_disjoint_defect_maximal_bound P E C
    {ω | A < |stableLevyPartialSum X N ω|} hE hC
    (fun i j hij => stableLevyFirstExitEvent_disjoint X (A+R) (fun h => hij (Fin.ext h))) hInd
    (fun j => stableLevyFirstExitEvent_terminal_or_future X A R N j.val (Nat.le_of_lt_succ j.isLt))
    δ (fun j => htail j.val (Nat.le_of_lt_succ j.isLt))
  rw [stableLevyFirstExitEvent_union] at hb
  exact hb

end ProSto.Basics
