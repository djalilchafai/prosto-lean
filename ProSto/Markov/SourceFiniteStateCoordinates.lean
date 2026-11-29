import ProSto.Markov.SourceInvariantGeneratorEigenvector
import ProSto.Markov.FiniteSourceInvariantProjection
import ProSto.Markov.KolmogorovFullSourceTheorem

/-! Finite-state measures, test functions, and the transition matrix. -/
open MeasureTheory Set Matrix
open scoped ENNReal Matrix
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Actual chapter measures are in bijection with nonzero nonnegative real rows. -/
def finiteStateMeasureRowEquiv :
    {μ : Measure E // μ ≠ 0 ∧ ∀ x, μ {x} ≠ ⊤} ≃
      {v : E → ℝ // (∀ x, 0 ≤ v x) ∧ v ≠ 0} where
  toFun μ := ⟨fun x => (μ.val {x}).toReal, fun _ => ENNReal.toReal_nonneg, by
    intro hz
    apply μ.property.1
    apply Measure.ext_of_singleton
    intro x
    exact ((ENNReal.toReal_eq_zero_iff _).mp (congrFun hz x)).resolve_right (μ.property.2 x)⟩
  invFun v := ⟨sourceReversibleWeightMeasure (fun x => ENNReal.ofReal (v.val x)), by
    constructor
    · intro h
      apply v.property.2
      funext x
      have z := congrArg (fun μ : Measure E => μ {x}) h
      rw [sourceReversibleWeightMeasure_singleton] at z
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp z) (v.property.1 x)
    · intro x;rw [sourceReversibleWeightMeasure_singleton];exact ENNReal.ofReal_ne_top⟩
  left_inv μ := by
    apply Subtype.ext
    apply Measure.ext_of_singleton
    intro x
    rw [sourceReversibleWeightMeasure_singleton,ENNReal.ofReal_toReal (μ.property.2 x)]
  right_inv v := by
    apply Subtype.ext
    funext x
    exact (congrArg ENNReal.toReal (sourceReversibleWeightMeasure_singleton _ x)).trans
      (ENNReal.toReal_ofReal (v.property.1 x))

theorem finite_state_coordinate_identifications (K : E → E → ℝ≥0∞) :
    (∀ (μ : {μ : Measure E // μ ≠ 0 ∧ ∀ x, μ {x} ≠ ⊤}) x,
      (finiteStateMeasureRowEquiv μ).val x = μ.val.real {x}) ∧
      (∃ A : Matrix (Fin (Fintype.card E)) (Fin (Fintype.card E)) ℝ≥0∞,
        ∀ x y, A (Fintype.equivFin E x) (Fintype.equivFin E y) = K x y) ∧
      (∀ f : E → ℝ, ∃! v : Fin (Fintype.card E) → ℝ, ∀ x, v (Fintype.equivFin E x) = f x) ∧
      (fun x y : E => (countableKernelPower K 0 x y).toReal) = (1 : Matrix E E ℝ) := by
  refine ⟨fun _ _ => rfl,⟨fun i j => K ((Fintype.equivFin E).symm i) ((Fintype.equivFin E).symm j),by simp⟩,?_,?_⟩
  · intro f
    refine ⟨fun i => f ((Fintype.equivFin E).symm i),by simp,?_⟩
    intro v hv
    funext i
    simpa using hv ((Fintype.equivFin E).symm i)
  · ext x y
    by_cases eq : x=y <;> simp [countableKernelPower,Matrix.one_apply,eq]

theorem finite_state_measure_and_tests (μ : Measure E) (hne : μ ≠ 0)
    (hf : ∀ x : E, μ {x} ≠ ⊤) :
    μ univ < ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ∀ f : E → ℝ, (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) ∧ Integrable f μ := by
  have mass := congrArg (fun η : Measure E => η univ) (Measure.sum_smul_dirac μ)
  rw [Measure.sum_apply _ MeasurableSet.univ] at mass
  have total : μ univ = ∑' x : E, μ {x} := by
    simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using mass.symm
  have finite : μ univ < ⊤ := total ▸ finite_source_weight_total_lt_top _ hf
  letI : IsFiniteMeasure μ := ⟨finite⟩
  refine ⟨finite,⟨ENNReal.inv_mul_cancel (by simpa using hne) finite.ne⟩,?_⟩
  intro f
  have bound (x : E) : ‖f x‖ ≤ ∑ y : E, ‖f y‖ :=
    Finset.single_le_sum (f := fun y : E => ‖f y‖) (fun y _ => norm_nonneg _) (Finset.mem_univ x)
  exact ⟨⟨_,bound⟩,(integrable_const _).mono' (measurable_of_countable f).aestronglyMeasurable
    (Filter.Eventually.of_forall bound)⟩

theorem finite_state_invariant_and_harmonic (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y = 1)
    (μ : Measure E) (hne : μ ≠ 0) (hf : ∀ x : E, μ {x} ≠ ⊤) :
    let A : Matrix E E ℝ := fun x y => (K x y).toReal
    (chapterInvariantMeasure K μ ↔ Module.End.HasEigenvector A.transpose.toLin' 1 (fun x => μ.real {x})) ∧
      (chapterInvariantMeasure K μ → IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
        chapterInvariantMeasure K ((μ univ)⁻¹ • μ)) ∧
      ∀ f : E → ℝ,
        ((∀ x, ∑' y, A x y * f y = f x) ↔ A *ᵥ f = f) ∧
        (A *ᵥ f = f ↔ f ∈ LinearMap.ker ((A - 1).toLin')) ∧
        (f ≠ 0 → (A *ᵥ f = f ↔ Module.End.HasEigenvector A.toLin' 1 f)) := by
  intro A
  refine ⟨(finite_invariant_transpose_eigenvector K hr μ hne hf).trans
    (and_iff_right (fun _ => ENNReal.toReal_nonneg)),fun hm => finite_invariant_measure_normalization K μ hm
      (finite_state_measure_and_tests μ hne hf).1.ne,?_⟩
  intro f
  refine ⟨?_,?_,?_⟩
  · change (∀ x, ∑' y, A x y * f y = f x) ↔ (fun x => ∑ y, A x y * f y) = f
    simp only [tsum_fintype, funext_iff]
  · simp [LinearMap.mem_ker,Matrix.toLin'_apply,Matrix.sub_mulVec,sub_eq_zero]
  · intro h
    simp [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,h]

end ProSto.Markov
