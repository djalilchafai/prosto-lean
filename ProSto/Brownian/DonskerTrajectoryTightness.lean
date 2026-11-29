import ProSto.Brownian.DonskerCompactFamilies
import ProSto.Brownian.DonskerCompactModulus
import ProSto.Brownian.DonskerUniformBounds
import ProSto.Brownian.DonskerTightnessBudgets
import Mathlib.MeasureTheory.Measure.Tight

/-! Actual tightness of the trajectory laws, constructed in the printed
order after the TLC finite-dimensional step. A common compact path set is
built from the derived finite-variance bounds and moduli; neither compact
containment nor tightness is an input. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_trajectory_compact_containment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (v : ℝ) (hv : 0 < v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set C(ℝ≥0, ℝ), IsCompact K ∧ ∀ n : ℕ,
      (P.map (donskerPath X v n)) Kᶜ ≤ ENNReal.ofReal ε := by
  classical
  have hBounds (R : ℕ) := donsker_original_uniform_compact_bound P X hm hi heq hL2 hc v hv
    ((R : ℝ≥0)+1) (donskerBoundBudget ε R) (donskerBoundBudget_pos ε hε R)
  choose M hMpos hMprob using hBounds
  have hModuli (R j : ℕ) := donsker_original_uniform_compact_modulus P X hm hi heq hL2 hc v hv
    ((R : ℝ≥0)+1) (by positivity) (1/((j : ℝ)+1)) (donskerModulusBudget ε R j)
    (by positivity) (donskerModulusBudget_pos ε hε R j)
  choose δ hδpos hδprob using hModuli
  let K := donskerCompactFamily M δ
  have hK : IsCompact K := donskerCompactFamily_isCompact M δ hδpos
  let A := fun (R n : ℕ) => {ω | M R < ‖donskerHorizonWalk X v n ((R : ℝ≥0)+1) ω‖}
  let D := fun (R j n : ℕ) => {ω | ∃ s t : ℝ≥0, s ≤ (R : ℝ≥0)+1 ∧ t ≤ (R : ℝ≥0)+1 ∧
    dist s t ≤ δ R j ∧ 1/((j : ℝ)+1) < |donskerWalk X v n s ω-donskerWalk X v n t ω|}
  refine ⟨K,hK,fun n => ?_⟩
  have hsub : {ω | donskerPath X v n ω ∉ K} ⊆ (⋃ R : ℕ, A R n) ∪ (⋃ R : ℕ, ⋃ j : ℕ, D R j n) := by
    intro ω hω
    by_contra hnot
    apply hω
    intro R
    constructor
    · intro t ht
      have hNorm : ‖donskerHorizonWalk X v n ((R : ℝ≥0)+1) ω‖ ≤ M R :=
        le_of_not_gt (fun h => hnot (Or.inl (mem_iUnion.mpr ⟨R,h⟩)))
      have hh := (donskerHorizonWalk X v n ((R : ℝ≥0)+1) ω).norm_coe_le_norm ⟨t,⟨bot_le,ht⟩⟩
      exact hh.trans hNorm
    · intro j s t hs ht hd
      exact le_of_not_gt (fun h => hnot (Or.inr (mem_iUnion.mpr ⟨R,
        mem_iUnion.mpr ⟨j,⟨s,t,hs,ht,hd,h⟩⟩⟩)))
  calc
    (P.map (donskerPath X v n)) Kᶜ = P {ω | donskerPath X v n ω ∉ K} :=
      Measure.map_apply (donskerPath_measurable X hm v n) hK.isClosed.measurableSet.compl
    _ ≤ P ((⋃ R : ℕ, A R n) ∪ (⋃ R : ℕ, ⋃ j : ℕ, D R j n)) := measure_mono hsub
    _ ≤ P (⋃ R : ℕ, A R n) + P (⋃ R : ℕ, ⋃ j : ℕ, D R j n) := measure_union_le _ _
    _ ≤ (∑' R : ℕ, P (A R n)) + (∑' R : ℕ, ∑' j : ℕ, P (D R j n)) :=
      add_le_add (measure_iUnion_le _) ((measure_iUnion_le _).trans
        (ENNReal.tsum_le_tsum fun R => measure_iUnion_le _))
    _ ≤ (∑' R : ℕ, ENNReal.ofReal (donskerBoundBudget ε R)) +
        (∑' R : ℕ, ∑' j : ℕ, ENNReal.ofReal (donskerModulusBudget ε R j)) :=
      add_le_add (ENNReal.tsum_le_tsum fun R => hMprob R n)
        (ENNReal.tsum_le_tsum fun R => ENNReal.tsum_le_tsum fun j => hδprob R j n)
    _ = ENNReal.ofReal ε := donsker_tightness_budgets_sum ε hε.le

theorem donsker_trajectory_laws_tight {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (v : ℝ) (hv : 0 < v) :
    IsTightMeasureSet (Set.range (fun n => P.map (donskerPath X v n))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε=∞
  · subst ε
    exact ⟨∅,isCompact_empty,fun _ _ => le_top⟩
  have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨K,hK,hprob⟩ := donsker_trajectory_compact_containment P X hm hi heq hL2 hc v hv ε.toReal hεR
  refine ⟨K,hK,?_⟩
  rintro μ ⟨n,rfl⟩
  simpa only [ENNReal.ofReal_toReal htop] using hprob n

end ProSto.Brownian
