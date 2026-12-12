import ProSto.Poisson.SourcePoissonPathSpaceRemark

/-!
# Path space of the PPS: law determined by increments over ordered times

Repair for `ch-poisson.tex` remark "Topologies fonctionnelles" (lines 731–735),
"c'est-à-dire la loi jointe des accroissements": only increments over
nondecreasing time sequences `t_0 ≤ t_1 ≤ ⋯` are used. Each finite set of
times is enumerated increasingly, and the finite-dimensional distribution is
recovered from the initial value and the integer increments by telescoping.
-/
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

/-- Equal joint laws of the initial value and the increments over every
nondecreasing time sequence imply equal laws on the càdlàg path space. -/
theorem source_cadlag_law_ext_ordered_increments (μ ν : Measure SourceCadlagSpace)
    [IsFiniteMeasure μ]
    (h : ∀ (k : ℕ) (t : ℕ → ℝ≥0), Monotone t →
      μ.map (sourceCadlagIncrements k t) = ν.map (sourceCadlagIncrements k t)) : μ = ν := by
  apply source_cadlag_law_ext
  intro I
  have hr : Measurable (fun f : SourceCadlagSpace => I.restrict f.val) :=
    (Finset.measurable_restrict I).comp measurable_subtypeVal
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · -- empty set of times: only the total masses matter
    have hI : I = ∅ := Finset.card_eq_zero.mp h0
    subst hI
    have hu : μ univ = ν univ := by
      have := congrArg (fun m : Measure _ => m univ) (h 0 (fun _ => 0) (fun _ _ _ => le_rfl))
      simpa only [Measure.map_apply (measurable_sourceCadlagIncrements 0 _) MeasurableSet.univ,
        preimage_univ] using this
    ext S hS
    rw [Measure.map_apply hr hS, Measure.map_apply hr hS]
    rcases S.eq_empty_or_nonempty with hS0 | ⟨a, ha⟩
    · simp [hS0]
    · have hS1 : S = univ := Set.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha
      simp only [hS1, preimage_univ]; exact hu
  · obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, by omega⟩
    let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    let t : ℕ → ℝ≥0 := fun j => (e ⟨min j n, by omega⟩ : ℝ≥0)
    have ht : Monotone t := by
      intro a b hab
      apply e.monotone
      show min a n ≤ min b n
      exact min_le_min_right n hab
    let R : ℕ × (Fin n → ℤ) → (I → ℕ) := fun p x =>
      ((p.1 : ℤ) + ∑ j ∈ Finset.range (e.symm x).val,
        (if hj : j < n then p.2 ⟨j, hj⟩ else 0)).toNat
    have hR : Measurable R := measurable_of_countable R
    have he : (fun f : SourceCadlagSpace => I.restrict f.val) =
        R ∘ sourceCadlagIncrements n t := by
      funext f x
      simp only [Function.comp_apply, R, sourceCadlagIncrements]
      have hi : (e.symm x).val ≤ n := by have := (e.symm x).isLt; omega
      have hsum : ∑ j ∈ Finset.range (e.symm x).val,
          (if hj : j < n then ((f.val (t (j+1)) : ℤ) - f.val (t j)) else 0) =
          ∑ j ∈ Finset.range (e.symm x).val, ((f.val (t (j+1)) : ℤ) - f.val (t j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [dite_eq_left ((Finset.mem_range.mp hj).trans_le hi)]
      have htel := Finset.sum_range_sub (fun j => (f.val (t j) : ℤ)) (e.symm x).val
      rw [hsum, htel]
      have htx : t (e.symm x).val = x := by
        simp only [t, min_eq_left hi]
        exact congrArg Subtype.val (e.apply_symm_apply x)
      rw [htx]
      simp [Finset.restrict]
    rw [he, ← Measure.map_map hR (measurable_sourceCadlagIncrements n t),
      ← Measure.map_map hR (measurable_sourceCadlagIncrements n t), h n t ht]

end ProSto.Poisson
