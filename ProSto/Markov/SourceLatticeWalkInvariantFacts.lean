import ProSto.Markov.SourcePolyaLatticeClassification
import ProSto.Markov.SourcePositiveNullInvariantMeasures
import ProSto.Markov.KolmogorovFullSourceTheorem

/-! Simple random walk on `ℤ^d`, ch-markov.tex lines 3991–3994: all states
communicate, positive multiples of the counting measure are invariant and
reversible, and there is no invariant law. (The uniqueness statement "the only
invariant measures are multiples of counting measure" is not covered here.) -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem latticeWalk_symmetric (d : ℕ) (hd : 0 < d) (x y : Fin d → ℤ) :
    latticeWalkStepKernel d hd x {y} = latticeWalkStepKernel d hd y {x} := by
  rw [latticeWalkStepKernel_atom, latticeWalkStepKernel_atom]
  have habs (i : Fin d) : (x i - y i).natAbs = (y i - x i).natAbs := by
    rw [← neg_sub (y i) (x i), Int.natAbs_neg]
  simp only [habs]

/-- Lines 3991–3994: irreducibility; every positive finite multiple of the
counting measure is an invariant and reversible measure; there is no invariant
probability measure. -/
theorem latticeWalk_irreducible_reversible_no_law (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let hr := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)
    (∀ x y, sourceKernelLeads K x y) ∧
    (∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ →
      chapterInvariantMeasure K (c • Measure.count) ∧ SourceReversibleMeasure K (c • Measure.count)) ∧
    ¬ ∃ π : Measure (Fin d → ℤ), IsProbabilityMeasure π ∧ chapterInvariantMeasure K π := by
  intro K hr
  have hpolya := polya_lattice_walk_classification d hd
  have hi : ∀ x y, sourceKernelLeads K x y := hpolya.1
  have hsym : ∀ x y, K x y = K y x := latticeWalk_symmetric d hd
  have hcount (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
      chapterInvariantMeasure K (c • Measure.count) ∧ SourceReversibleMeasure K (c • Measure.count) := by
    have hat (x : Fin d → ℤ) : (c • Measure.count) {x} = c := by simp
    have hne : c • (Measure.count : Measure (Fin d → ℤ)) ≠ 0 := by
      intro h0
      have := hat 0
      rw [h0] at this
      exact hc0 (by simpa using this.symm)
    refine ⟨⟨hne, fun x => by rw [hat]; exact hct, fun y => ?_⟩, ⟨fun x => by rw [hat]; exact hct, hne, ?_⟩⟩
    · simp only [hat]
      rw [ENNReal.tsum_mul_right]
      have : (∑' z, K z y) = 1 := by
        rw [show (fun z => K z y) = fun z => K y z from funext fun z => hsym z y]
        exact hr y
      rw [this, one_mul]
    · intro x y
      simp only [hat]
      rw [hsym x y]
  refine ⟨hi, hcount, ?_⟩
  rintro ⟨π, hπ, hinv⟩
  have hpos := original_invariant_law_implies_positive_recurrence K hr hi π hinv
  by_cases hlow : d ≤ 2
  · have hrec : CanonicalKernelRecurrent K hr := fun x =>
      (sourceStateRecurrent_iff_actual_return K hr x).mp (hpos x).1
    obtain ⟨x, hx⟩ : ∃ x, π {x} ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : π Set.univ = 0 := by
        rw [← Set.iUnion_of_singleton (α := Fin d → ℤ)]
        exact measure_iUnion_null hall
      simp at this
    have h1 := (positive_null_invariant_measure_dichotomy K hr hi hrec x).1
    have eπ := h1 π hinv
    have ec := h1 _ (hcount 1 one_ne_zero ENNReal.one_ne_top).1
    have hc1 : ((1 : ℝ≥0∞) • (Measure.count : Measure (Fin d → ℤ))) {x} = 1 := by simp
    rw [hc1, one_smul] at ec
    have : π = π {x} • (Measure.count : Measure (Fin d → ℤ)) := by
      rw [eπ]; congr 1
      · rw [← eπ]
      · rw [one_smul] at ec; exact ec.symm
    have huniv := congrArg (fun m : Measure (Fin d → ℤ) => m Set.univ) this
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ] at huniv
    have hinf : (Measure.count : Measure (Fin d → ℤ)) Set.univ = ⊤ := by
      haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      apply Measure.count_apply_infinite
      rw [Set.infinite_univ_iff]
      exact Infinite.of_injective (fun n : ℤ => fun _ : Fin d => n) (fun a b hab => congrFun hab ⟨0, hd⟩)
    rw [hinf, ENNReal.mul_top hx] at huniv
    exact ENNReal.one_ne_top huniv
  · have htr := (hpolya.2.2 (by omega) 0).2
    exact (sourceStateTransient_iff_not_recurrent K hr 0).mp htr (hpos 0).1

end ProSto.Markov
