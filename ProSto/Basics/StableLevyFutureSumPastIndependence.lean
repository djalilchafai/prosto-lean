import ProSto.Martingales.SimpleWalkIncrementFiltration
import Mathlib.Probability.Independence.Integration

/-! A future finite sum is independent of the actual entire finite
increment history. This is derived from mutual independence and disjoint
indices; no stopping or maximal-inequality contract is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Martingales

theorem stableLevy_future_sum_independent_history {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (j N : ℕ) :
    Indep ((borel ℝ).comap (fun ω => ∑ i ∈ Finset.Ico j N, X i ω))
      (simpleWalkPastSigma (simpleWalkIncrementHistory X j)) P := by
  have hd : Disjoint (Finset.Ico j N) (Finset.range j) := by
    apply Finset.disjoint_left.mpr
    intro i hi hr
    simp only [Finset.mem_Ico,Finset.mem_range] at hi hr
    omega
  have h := hi.indepFun_finset (Finset.Ico j N) (Finset.range j) hd hm
  have hc := h.comp
    (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))
    (measurable_pi_iff.mpr (fun i : Fin j =>
      measurable_pi_apply (⟨i.val,Finset.mem_range.mpr i.isLt⟩ : Finset.range j)))
  change IndepFun (fun ω => ∑ i : Finset.Ico j N, X i.val ω) (simpleWalkIncrementHistory X j) P at hc
  have he : (fun ω => ∑ i : Finset.Ico j N, X i.val ω) =
      fun ω => ∑ i ∈ Finset.Ico j N, X i ω := by
    funext ω
    exact (Finset.sum_coe_sort (Finset.Ico j N) (fun i => X i ω))
  rw [he] at hc
  rw [simpleWalkPastSigma_eq_comap]
  have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
  rw [hb]
  exact (IndepFun_iff_Indep _ _ _).mp hc

end ProSto.Basics
