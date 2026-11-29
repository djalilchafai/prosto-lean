import ProSto.Markov.SourceUniformReturnMomentMixing
import ProSto.Markov.FiniteAndIidPositiveRecurrence

/-! A positive recurrent aperiodic chain can have unbounded first return means. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem positive_recurrence_without_uniform_first_return_moment :
    let p := geometricIidMass
    let Q := iidProbabilityKernel p
    let rows := iidProbabilityKernel_row_sum p geometricIidMass_sum
    (∑' x, p x) = 1 ∧ InvariantENNWeight Q p ∧
      (∀ x y : ℕ, 0 < Q x y) ∧ (∀ x y, sourceKernelLeads Q x y) ∧
      CanonicalKernelRecurrent Q rows ∧ (∀ x,canonicalMeanReturnTime Q rows x < ⊤) ∧
      uniformReturnMoment Q rows 1 = ⊤ := by
  intro p Q rows
  have h := geometricIid_infinite_positiveRecurrent
  refine ⟨geometricIidMass_sum,iidProbabilityKernel_invariant p geometricIidMass_sum,
    fun _ y => geometricIidMass_pos y,iidProbabilityKernel_irreducible p geometricIidMass_pos,
    h.2.1,fun x => (h.2.2.1 x).1,?_⟩
  let M := uniformReturnMoment Q rows 1
  by_contra hf
  have hfin : M ≠ ⊤ := hf
  have bound (x : ℕ) : canonicalMeanReturnTime Q rows x ≤ M := by
    change _ ≤ ⨆ y, ∫⁻ ω, (optionNatToENNReal (actualFirstReturn y ω))^1 ∂(canonicalSourceLawFrom Q rows y).measure
    simp only [pow_one]
    exact le_iSup (canonicalMeanReturnTime Q rows) x
  have f := ENNReal.finite_const_le_of_tsum_ne_top (geometricIidMass_sum.trans_ne ENNReal.one_ne_top)
    (ENNReal.inv_ne_zero.mpr hfin)
  have all : (univ : Set ℕ).Finite := f.subset fun x _ =>
    (ENNReal.inv_le_inv.mpr (bound x)).trans_eq (h.2.2.1 x).2.symm
  exact Set.infinite_univ all

end ProSto.Markov
