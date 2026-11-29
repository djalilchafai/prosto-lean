import ProSto.Basics.StableLevyM1ParametrizationIntervals
import ProSto.Basics.StableLevyJ1FiniteKnotAlignment
import Mathlib.Data.Finset.Sort

/-! Actual finite ordered graph cuts can be aligned between any two
continuous monotone onto parametrizations of the same graph. Derived
threshold inequalities retain graph order, including flat fibers. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem StableLevyM1Parametrization.finite_alignment {x : StableLevyJ1Path}
    (p q : StableLevyM1Parametrization x) (S : Finset (StableLevyM1CompletedGraph x))
    (hS : ∀ z ∈ S,p.curve 0 < z ∧ z < p.curve 1) :
    ∃ σ : StableLevyJ1TimeChange,∀ z ∈ S,∀ t : StableLevyJ1Time,
      (z < q.curve t → z ≤ p.curve (σ t)) ∧
      (q.curve t < z → p.curve (σ t) ≤ z) := by
  classical
  let O : Fin S.card ≃o S := S.orderIsoOfFin rfl
  choose a ha using (fun i : Fin S.card => p.surjective (O i).val)
  choose b hb using (fun i : Fin S.card => q.surjective (O i).val)
  have haMono : StrictMono a := by
    intro i j hij
    have hg : (O i).val < (O j).val := O.strictMono hij
    by_contra h
    have hh := p.monotone (not_lt.mp h)
    rw [ha j,ha i] at hh
    exact not_le_of_gt hg hh
  have hbMono : StrictMono b := by
    intro i j hij
    have hg : (O i).val < (O j).val := O.strictMono hij
    by_contra h
    have hh := q.monotone (not_lt.mp h)
    rw [hb j,hb i] at hh
    exact not_le_of_gt hg hh
  have haEnd (i : Fin S.card) : 0 < a i ∧ a i < 1 := by
    have hh := hS (O i).val (O i).property
    constructor
    · by_contra h
      have hm := p.monotone (not_lt.mp h)
      rw [ha i] at hm
      exact not_le_of_gt hh.1 hm
    · by_contra h
      have hm := p.monotone (not_lt.mp h)
      rw [ha i] at hm
      exact not_le_of_gt hh.2 hm
  have hbEnd (i : Fin S.card) : 0 < b i ∧ b i < 1 := by
    have hh := hS (O i).val (O i).property
    rw [p.initial_eq q,p.terminal_eq q] at hh
    constructor
    · by_contra h
      have hm := q.monotone (not_lt.mp h)
      rw [hb i] at hm
      exact not_le_of_gt hh.1 hm
    · by_contra h
      have hm := q.monotone (not_lt.mp h)
      rw [hb i] at hm
      exact not_le_of_gt hh.2 hm
  obtain ⟨σ,hσ,hbound⟩ := stableLevyJ1_finite_knots_alignment S.card b a hbMono haMono hbEnd haEnd
  refine ⟨σ,fun z hz t => ?_⟩
  let i := O.symm ⟨z,hz⟩
  have he : (O i).val = z := congrArg Subtype.val (O.apply_symm_apply ⟨z,hz⟩)
  have hpa : p.curve (a i) = z := (ha i).trans he
  have hqb : q.curve (b i) = z := (hb i).trans he
  constructor
  · intro hzt
    have hbt : b i < t := by
      by_contra h
      have hh := q.monotone (not_lt.mp h)
      rw [hqb] at hh
      exact not_le_of_gt hzt hh
    have hh := p.monotone (σ.strictMono hbt).le
    rw [hσ i,hpa] at hh
    exact hh
  · intro htz
    have htb : t < b i := by
      by_contra h
      have hh := q.monotone (not_lt.mp h)
      rw [hqb] at hh
      exact not_le_of_gt htz hh
    have hh := p.monotone (σ.strictMono htb).le
    rw [hσ i,hpa] at hh
    exact hh

end ProSto.Basics
