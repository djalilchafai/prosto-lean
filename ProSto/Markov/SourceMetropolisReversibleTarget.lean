import ProSto.Markov.MetropolisFullSourceTheorem
import ProSto.Markov.MetropolisDiagonalStochastic
import ProSto.Markov.KolmogorovFullSourceTheorem

/-! The original target is a reversible measure for Metropolis–Hastings. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

private theorem accepted_flow (a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    a * (p * mhAcceptance a b p q) = min (a*p) (b*q) := by
  by_cases h : 0 < a*p
  · have ppos : 0 < p := lt_of_le_of_ne hp fun hz => by simp [←hz] at h
    rw [mhAcceptance, ite_eq_left ppos, ← mul_assoc, mul_min_of_nonneg _ _ h.le, mul_one]
    congr 1
    have an : a ≠ 0 := fun z => by simp [z] at h
    field_simp [an,ppos.ne']
  · have zero := le_antisymm (not_lt.mp h) (mul_nonneg ha hp)
    rw [← mul_assoc,zero,zero_mul,min_eq_left (mul_nonneg hb hq)]

/-- Complete the accepted off-diagonal entries by the source holding probability. -/
def targetMetropolisKernel (μ : Measure E) (R : E → E → ℝ≥0∞) : E → E → ℝ≥0∞ :=
  mhCompletedTransition (fun x y => ENNReal.ofReal ((R x y).toReal *
    mhAcceptance (μ.real {x}) (μ.real {y}) (R x y).toReal (R y x).toReal))

omit [MeasurableSingletonClass E] in
theorem original_metropolis_reversible_target (μ : Measure E) (nonzero : μ ≠ 0)
    (finite : ∀ x, μ {x} ≠ ⊤) (R : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y, R x y = 1) :
    (∀ x, ∑' y, targetMetropolisKernel μ R x y = 1) ∧
      SourceReversibleMeasure (targetMetropolisKernel μ R) μ := by
  classical
  let Q (x y : E) : ℝ≥0∞ := ENNReal.ofReal ((R x y).toReal *
    mhAcceptance (μ.real {x}) (μ.real {y}) (R x y).toReal (R y x).toReal)
  have rFin (x y : E) : R x y ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    ((ENNReal.le_tsum y).trans (rows x).le)
  have bounded (x y : E) (_ : y ≠ x) : Q x y ≤ R x y := by
    apply (ENNReal.ofReal_le_iff_le_toReal (rFin x y)).mpr
    apply mul_le_of_le_one_right ENNReal.toReal_nonneg
    unfold mhAcceptance
    split_ifs
    · exact min_le_left _ _
    · norm_num
  refine ⟨fun x => (mh_diagonal_completion_stochastic_row R Q rows bounded x).2.2,finite,nonzero,?_⟩
  intro x y
  by_cases h : x=y
  · subst y; rfl
  change μ {x} * mhCompletedTransition Q x y = μ {y} * mhCompletedTransition Q y x
  simp [mhCompletedTransition, h, Ne.symm h]
  have balance (x y : E) : μ {x} * Q x y =
      ENNReal.ofReal (min (μ.real {x} * (R x y).toReal) (μ.real {y} * (R y x).toReal)) := by
    have hreal := accepted_flow (μ.real {x}) (μ.real {y}) (R x y).toReal (R y x).toReal
      measureReal_nonneg measureReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [←hreal,ENNReal.ofReal_mul measureReal_nonneg]
    simp only [Measure.real, ENNReal.ofReal_toReal (finite x), Q]
  rw [balance,balance,min_comm]

end ProSto.Markov
