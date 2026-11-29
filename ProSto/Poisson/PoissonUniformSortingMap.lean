import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Pi

/-! The actual sorting map used in the printed definition of STU. Its
measurability is obtained from finitely many order regions, including ties. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Poisson

def poissonUniformSort (n : ℕ) (w : Fin n → ℝ) : Fin n → ℝ :=
  w ∘ Tuple.sort w

theorem poissonUniformSort_monotone (n : ℕ) (w : Fin n → ℝ) :
    Monotone (poissonUniformSort n w) := Tuple.monotone_sort w

theorem poissonUniformSort_permutation (n : ℕ) (w : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    poissonUniformSort n (w ∘ σ) = poissonUniformSort n w :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

theorem poissonUniformSort_of_monotone (n : ℕ) (w : Fin n → ℝ) (hw : Monotone w) :
    poissonUniformSort n w = w := by
  have h := Tuple.sort_eq_refl_iff_monotone.mpr hw
  simp [poissonUniformSort, h]

theorem poissonUniformSort_strictMono (n : ℕ) (w : Fin n → ℝ)
    (hw : Function.Injective w) : StrictMono (poissonUniformSort n w) :=
  (poissonUniformSort_monotone n w).strictMono_of_injective
    (hw.comp (Tuple.sort w).injective)

theorem poissonUniformSort_region_measurable (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {w : Fin n → ℝ | Tuple.sort w = σ} := by
  have he : {w : Fin n → ℝ | Tuple.sort w = σ} =
      {w | Monotone (w ∘ σ) ∧ ∀ i j, i < j → w (σ i) = w (σ j) → σ i < σ j} := by
    ext w
    exact eq_comm.trans Tuple.eq_sort_iff
  rw [he]
  apply MeasurableSet.inter
  · change MeasurableSet {w : Fin n → ℝ | ∀ i j, i ≤ j → w (σ i) ≤ w (σ j)}
    simp only [← Set.iInter_ofPred]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · change MeasurableSet {w : Fin n → ℝ | ∀ i j, i < j → w (σ i) = w (σ j) → σ i < σ j}
    have he' : {w : Fin n → ℝ | ∀ i j, i < j → w (σ i) = w (σ j) → σ i < σ j} =
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {w | w (σ i) = w (σ j) → σ i < σ j} := by ext w; simp
    rw [he']
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    by_cases h : σ i < σ j
    · simp [h]
    · simpa only [h, imp_false, Set.compl_ofPred] using
        (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl

theorem poissonUniformSort_measurable (n : ℕ) : Measurable (poissonUniformSort n) := by
  classical
  apply Measurable.of_eval
  intro i
  have he : (fun w : Fin n → ℝ => poissonUniformSort n w i) =
      fun w => ∑ σ : Equiv.Perm (Fin n), if Tuple.sort w = σ then w (σ i) else 0 := by
    funext w
    simp [poissonUniformSort]
  rw [he]
  exact Finset.measurable_sum _ fun σ _ =>
    (measurable_pi_apply (σ i)).ite (poissonUniformSort_region_measurable n σ) measurable_const

end ProSto.Poisson
