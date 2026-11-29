import ProSto.Markov.SourceInvariantMeasureEquilibrium
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Invariant measures as left null vectors of the generator or eigenvectors
of the transposed transition matrix; French Markov lines 1630–1633. -/
open MeasureTheory Set
open scoped ENNReal Matrix
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

private theorem invariant_real_columns (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y = 1)
    (μ : Measure E) (hne : μ ≠ 0) (hf : ∀ x : E, μ {x} ≠ ⊤) :
    chapterInvariantMeasure K μ ↔ ∀ y, HasSum (fun x => (μ {x}).toReal * (K x y).toReal) (μ {y}).toReal := by
  have hK (x y : E) : K x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans_eq (hr x))
  rw [(invariant_measure_balance_and_fixed_point K μ hne hf).1]
  constructor
  · intro h y
    have hs := ENNReal.hasSum_toReal (f := fun x => μ {x} * K x y) (by rw [← h y]; exact hf y)
    rw [←ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (hf x) (hK x y)),←h y] at hs
    simpa only [ENNReal.toReal_mul] using hs
  · intro h y
    have hs := congrArg ENNReal.ofReal (h y).tsum_eq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (h y).summable,ENNReal.ofReal_toReal (hf y)] at hs
    simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hf _),
      ENNReal.ofReal_toReal (hK _ _)] using hs.symm

theorem invariant_measure_generator_zero (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y = 1)
    (μ : Measure E) (hne : μ ≠ 0) (hf : ∀ x : E, μ {x} ≠ ⊤) :
    chapterInvariantMeasure K μ ↔ ∀ y,
      HasSum (fun x => (μ {x}).toReal * ((K x y).toReal - (if x=y then 1 else 0))) 0 := by
  rw [invariant_real_columns K hr μ hne hf]
  have diag (y : E) : HasSum (fun x => (μ {x}).toReal * (if x=y then 1 else 0)) (μ {y}).toReal := by
    convert hasSum_ite_eq y (μ {y}).toReal using 1
    funext x
    by_cases hx : x=y <;> simp [hx]
  constructor
  · intro h y
    simpa only [mul_sub,sub_self] using (h y).sub (diag y)
  · intro h y
    simpa only [mul_sub,sub_add_cancel,zero_add] using (h y).add (diag y)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
/-- Left action on measures and right action on nonnegative test functions
are dual under their actual countable pairing, including infinite values. -/
theorem transition_positive_function_duality (K : E → E → ℝ≥0∞) (μ f : E → ℝ≥0∞) :
    (∑' y, (∑' x, μ x * K x y) * f y) = ∑' x, μ x * ∑' y, K x y * f y := by
  simp_rw [←ENNReal.tsum_mul_right,←ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

/-- Positive vector in the chapter's sense means a nonzero vector with
nonnegative coordinates; coordinates at uncharged states can vanish. -/
theorem finite_invariant_transpose_eigenvector [Fintype E] (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y, K x y = 1) (μ : Measure E) (hne : μ ≠ 0) (hf : ∀ x : E, μ {x} ≠ ⊤) :
    let A : Matrix E E ℝ := fun x y => (K x y).toReal
    let v := fun x : E => (μ {x}).toReal
    chapterInvariantMeasure K μ ↔ (∀ x, 0 ≤ v x) ∧ Module.End.HasEigenvector A.transpose.toLin' 1 v := by
  intro A v
  have hv : v ≠ 0 := by
    intro h
    apply hne
    apply Measure.ext_of_singleton
    intro x
    have hh : (μ {x}).toReal = 0 := congrFun h x
    exact (ENNReal.toReal_eq_zero_iff _).mp hh |>.resolve_right (hf x)
  rw [invariant_real_columns K hr μ hne hf]
  simp only [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,one_smul,
    Matrix.toLin'_apply]
  constructor
  · intro h
    refine ⟨fun _ => ENNReal.toReal_nonneg,(funext fun y => ?_),hv⟩
    change (∑ x, (K x y).toReal * (μ {x}).toReal) = (μ {y}).toReal
    simpa only [tsum_fintype,mul_comm] using (h y).tsum_eq
  · rintro ⟨_,he,_⟩ y
    have hy := congrFun he y
    change (∑ x, (K x y).toReal * (μ {x}).toReal) = (μ {y}).toReal at hy
    have hs := hasSum_fintype (fun x => (μ {x}).toReal*(K x y).toReal)
    have hvsum : (∑ x, (μ {x}).toReal*(K x y).toReal) = (μ {y}).toReal := by
      simpa only [mul_comm] using hy
    exact hvsum ▸ hs

end ProSto.Markov
