import ProSto.Markov.ReversibilityFunctionalFullSourceTheorem

/-! Pointwise matrix products and the two singleton tests in the proof of reversibility. -/
open MeasureTheory
open scoped ENNReal
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

omit [MeasurableSingletonClass E] [Countable E] in
theorem reversibility_diagonal_entries [DecidableEq E] (μ : Measure E) (K : Matrix E E ℝ≥0∞) :
    let D := Matrix.diagonal fun x => μ {x}
    (∀ x y, sourceCountableMatrixProduct D K x y = μ {x} * K x y ∧
      sourceCountableMatrixProduct K.transpose D x y = μ {y} * K y x) ∧
    (SourceDetailedBalance (fun x => μ {x}) K ↔
      sourceCountableMatrixProduct D K = sourceCountableMatrixProduct K.transpose D) :=
  ⟨fun x y => ⟨sourceCountableMatrixProduct_diagonal_left _ _ x y,
    sourceCountableMatrixProduct_diagonal_right _ _ x y⟩, sourceDetailedBalance_iff_matrix_identity _ _⟩

theorem reversibility_singleton_test (μ : Measure E) (finite : ∀ x, μ {x} ≠ ⊤)
    (K : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y, K x y = 1) :
    SourceDetailedBalance (fun x => μ {x}) K ↔
      ∀ x y, sourceComplexL2Pairing μ (sourceComplexKernelAverage K (sourceComplexAtom x))
          (sourceComplexAtom y) =
        sourceComplexL2Pairing μ (sourceComplexAtom x)
          (sourceComplexKernelAverage K (sourceComplexAtom y)) := by
  have hk (x y : E) : K x y ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) ((ENNReal.le_tsum y).trans (rows x).le)
  simp only [sourceComplexL2Pairing_right_atom, sourceComplexL2Pairing_left_atom,
    sourceComplexKernelAverage_atom, Complex.star_def, Complex.conj_ofReal]
  constructor
  · intro bal x y
    have eq := congrArg ENNReal.toReal (bal y x)
    simpa [Measure.real, Complex.real_smul, ENNReal.toReal_mul] using congrArg Complex.ofReal eq
  · intro test x y
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (finite x) (hk x y))
      (ENNReal.mul_ne_top (finite y) (hk y x))).mp
    simpa [Measure.real, Complex.real_smul, ENNReal.toReal_mul] using congrArg Complex.re (test y x)

theorem reversibility_self_adjoint_directions [DecidableEq E] (μ : Measure E)
    (finite : ∀ x, μ {x} ≠ ⊤) (K : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y, K x y = 1) :
    (SourceComplexL2SelfAdjointCondition μ K →
      ∀ x y, sourceComplexL2Pairing μ (sourceComplexKernelAverage K (sourceComplexAtom x))
          (sourceComplexAtom y) =
        sourceComplexL2Pairing μ (sourceComplexAtom x)
          (sourceComplexKernelAverage K (sourceComplexAtom y))) ∧
    (SourceDetailedBalance (fun x => μ {x}) K → SourceComplexL2SelfAdjointCondition μ K) := by
  have h := (revfonc_full_source_theorem μ finite K rows).2
  exact ⟨fun op => (reversibility_singleton_test μ finite K rows).mp (h.mpr op), h.mp⟩

end ProSto.Markov
