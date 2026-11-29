import ProSto.Markov.SourcePreReturnOccupation
import ProSto.Markov.SourceIntegerWalkRecurrence
import ProSto.Markov.InvariantProbabilityReturnFormula

/-! Positive and null recurrence, including all absorbing states and every
state of the simple symmetric integer walk. French lines 1752–1757. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

def chapterPositiveRecurrent (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1) (x : E) : Prop :=
  sourceStateRecurrent K hr x ∧ canonicalMeanReturnTime K hr x<⊤

def chapterNullRecurrent (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1) (x : E) : Prop :=
  sourceStateRecurrent K hr x ∧ canonicalMeanReturnTime K hr x=⊤

theorem recurrent_finite_infinite_mean_cases (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (x : E) (hx : sourceStateRecurrent K hr x) :
    (chapterPositiveRecurrent K hr x ↔ canonicalMeanReturnTime K hr x<⊤) ∧
    (chapterNullRecurrent K hr x ↔ canonicalMeanReturnTime K hr x=⊤) ∧
    (chapterPositiveRecurrent K hr x ↔ ¬ chapterNullRecurrent K hr x) := by
  simp [chapterPositiveRecurrent,chapterNullRecurrent,hx,lt_top_iff_ne_top]

theorem absorbing_state_positive_recurrent (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (x : E) (hc : sourceKernelClassClosed K hr {x}) :
    canonicalMeanReturnTime K hr x=1 ∧ chapterPositiveRecurrent K hr x := by
  let L := canonicalSourceLawFrom K hr x
  let := L.probability
  have hd := (absorbingState_iff_diagonal_one K hr x).mp hc
  have he : L.measure {ω | ω 1=x} = 1 := by
    rw [canonicalSourceLawFrom_marginal K hr,countableKernelPower_one,hd]
  have hret : sourceStateRecurrent K hr x := by
    apply (sourceStateRecurrent_iff_actual_return K hr x).mpr
    have ha : ∀ᵐ ω ∂L.measure, ω 1=x :=
      (ae_iff.mpr ((prob_compl_eq_zero_iff ((measurableSet_singleton x).preimage (measurable_pi_apply 1))).mpr he))
    filter_upwards [ha] with ω h using ⟨1,by decide,h⟩
  have hm : canonicalMeanReturnTime K hr x=1 := by
    rw [canonicalMeanReturnTime_eq_tsum]
    simp_rw [(pre_return_occupation_support K hr x).2.2 hc]
    exact probabilityMeasure_atom_sum (Measure.dirac x) inferInstance
  exact ⟨hm,hret,hm ▸ ENNReal.one_lt_top⟩

theorem symmetric_integer_walk_null_recurrent (x : ℤ) :
    chapterNullRecurrent symmetricIntegerWalkKernel symmetric_integer_walk_row_sum x := by
  have hrec := symmetric_integer_walk_all_recurrent x
  refine ⟨hrec,?_⟩
  have hcount : InvariantENNWeight symmetricIntegerWalkKernel (fun _ => 1) := by
    intro y
    have col (z : ℤ) : symmetricIntegerWalkKernel z y =
        (if z=y-1 then (2:ℝ≥0∞)⁻¹ else 0)+(if z=y+1 then (2:ℝ≥0∞)⁻¹ else 0) := by
      rw [symmetricIntegerWalkKernel,integerWalkStepKernel_diagonals,ENNReal.one_sub_inv_two]
      split_ifs <;> first | omega | simp_all
    simp_rw [col,mul_one]; rw [ENNReal.tsum_add]; simp [ENNReal.inv_two_add_inv_two]
  have h := invariantWeight_total_eq_mass_mul_meanReturnTime _ symmetric_integer_walk_row_sum
    (fun _ => 1) hcount (fun _ => ENNReal.one_ne_top) ⟨0,zero_lt_one⟩ symmetric_integer_walk_irreducible.2
    x ((sourceStateRecurrent_iff_actual_return _ _ _).mp hrec)
  simpa only [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,one_mul] using h.symm

end ProSto.Markov
