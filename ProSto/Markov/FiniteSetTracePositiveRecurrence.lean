import ProSto.Markov.FiniteSetTracePositivePaths
import ProSto.Markov.FiniteAndIidPositiveRecurrence

/-! `critrecpos`: apply the source finite-state positive-recurrence theorem
to the derived actual trace transition. The identification of successive
observed return times with this kernel is a separate stage. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The finite trace kernel has finite genuine canonical return means.
Only the original irreducibility and finite-set excursion means are premises. -/
theorem finiteSetTrace_positive_recurrence
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite) (hne : F.Nonempty)
    (hmean : ∀ x∈F,canonicalMeanPositiveSetHit K hK F x<⊤) :
    let Q := finiteSetTraceTransition K hK F
    let hQ := finiteSetTraceTransition_row_sum K hK F hmean
    CanonicalKernelRecurrent Q hQ ∧
      (∀ x : F,canonicalMeanReturnTime Q hQ x<⊤) ∧
      (∃! π : F → ℝ≥0∞,InvariantENNWeight Q π ∧ (∑' y,π y)=1) := by
  let := hF.fintype
  obtain ⟨x,hx⟩ := hne
  exact finite_irreducible_positiveRecurrent _ (finiteSetTraceTransition_row_sum K hK F hmean)
    (finiteSetTraceTransition_irreducible K hK F hirr) ⟨x,hx⟩

/-- A concrete finite uniform excursion-mean bound is derived, not assumed. -/
theorem finiteSet_excursion_mean_bound
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (F : Set E) (hF : F.Finite)
    (hmean : ∀ x∈F,canonicalMeanPositiveSetHit K hK F x<⊤) :
    ∃ M : ℝ≥0∞,M<⊤ ∧ ∀ x∈F,canonicalMeanPositiveSetHit K hK F x≤M := by
  let := hF.fintype
  refine ⟨∑ x : F,canonicalMeanPositiveSetHit K hK F x,
    ENNReal.sum_lt_top.mpr (fun x _ => hmean x x.prop),?_⟩
  intro x hx
  have h := Finset.single_le_sum (s := (Finset.univ : Finset F))
    (f := fun y : F => canonicalMeanPositiveSetHit K hK F y)
    (fun _ _ => zero_le) (Finset.mem_univ (⟨x,hx⟩ : F))
  exact h

end ProSto.Markov
