import ProSto.Brownian.ItoSourceElementarySums
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual Lebesgue-time × probability energy of a finite elementary
adapted integrand. The integral identity is derived from disjoint time
cells and the coefficient L2 bounds; it is not an energy contract. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
attribute [local instance] Classical.propDecidable

def itoSourceElementaryCell {Ω : Type*} (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ)
    (i : ℕ) (r : ℝ) (ω : Ω) : ℝ :=
  if r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) then U i ω else 0

def itoSourceElementaryIntegrand {Ω : Type*} (τ : ℕ → ℝ≥0)
    (U : ℕ → Ω → ℝ) (n : ℕ) (r : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, itoSourceElementaryCell τ U i r ω

lemma itoSource_time_cells_disjoint (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ioc (τ i : ℝ) (τ (i+1) : ℝ)) (Ioc (τ j : ℝ) (τ (j+1) : ℝ)) := by
  apply Set.disjoint_left.mpr
  intro r hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have ht : (τ (i+1) : ℝ) ≤ τ j := by exact_mod_cast hτ (Nat.succ_le_of_lt h)
    exact (not_lt.mpr (hi.2.trans ht)) hj.1
  · have ht : (τ (j+1) : ℝ) ≤ τ i := by exact_mod_cast hτ (Nat.succ_le_of_lt h)
    exact (not_lt.mpr (hj.2.trans ht)) hi.1

private lemma sum_square_disjoint (s : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, (f i)^2 := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · ring
  · intro j hj hji
    exact h i hi j hj hji.symm
  · intro hnot
    exact (hnot hi).elim

lemma itoSourceElementaryIntegrand_square {Ω : Type*}
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ) (n : ℕ) (r : ℝ) (ω : Ω) :
    (itoSourceElementaryIntegrand τ U n r ω)^2 =
      ∑ i ∈ Finset.range n, if r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) then (U i ω)^2 else 0 := by
  rw [itoSourceElementaryIntegrand, sum_square_disjoint]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [itoSourceElementaryCell]
    split_ifs <;> simp
  · intro i hi j hj hij
    by_cases hri : r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ)
    · have hrj : r ∉ Ioc (τ j : ℝ) (τ (j+1) : ℝ) :=
        fun h => Set.disjoint_left.mp (itoSource_time_cells_disjoint τ hτ hij) hri h
      simp only [itoSourceElementaryCell, ite_eq_right hrj, mul_zero]
    · simp only [itoSourceElementaryCell, ite_eq_right hri, zero_mul]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma itoSourceElementaryCell_measurable (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (i : ℕ) :
    Measurable (fun q : ℝ × Ω => itoSourceElementaryCell τ U i q.1 q.2) :=
  Measurable.ite (measurable_fst measurableSet_Ioc) ((hU i).comp measurable_snd) measurable_const

lemma itoSourceElementaryIntegrand_measurable (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (n : ℕ) :
    Measurable (fun q : ℝ × Ω => itoSourceElementaryIntegrand τ U n q.1 q.2) :=
  Finset.measurable_sum _ fun i hi => itoSourceElementaryCell_measurable τ U hU i

lemma itoSourceElementaryIntegrand_second (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) (r : ℝ) :
    (∫ ω, (itoSourceElementaryIntegrand τ U n r ω)^2 ∂P) =
      ∑ i ∈ Finset.range n, (Ioc (τ i : ℝ) (τ (i+1) : ℝ)).indicator
        (fun _ : ℝ => ∫ ω, (U i ω)^2 ∂P) r := by
  simp_rw [itoSourceElementaryIntegrand_square τ hτ U n r]
  have hi (i : ℕ) : Integrable (fun ω => if r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) then (U i ω)^2 else 0) P := by
    split_ifs
    · exact (hU2 i).integrable_sq
    · exact integrable_const 0
  rw [integral_finsetSum (Finset.range n) (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hr : r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) <;> simp [hr]

/-- The actual iterated time×probability energy is finite and equals the
finite interval energy appearing in the derived Itô isometry. -/
theorem itoSourceElementaryIntegrand_energy (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    Integrable (fun r : ℝ => ∫ ω, (itoSourceElementaryIntegrand τ U n r ω)^2 ∂P) volume ∧
    (∫ r : ℝ, ∫ ω, (itoSourceElementaryIntegrand τ U n r ω)^2 ∂P) =
      ∑ i ∈ Finset.range n, ((τ (i+1) : ℝ) - (τ i : ℝ)) * ∫ ω, (U i ω)^2 ∂P := by
  have hi (i : ℕ) : Integrable ((Ioc (τ i : ℝ) (τ (i+1) : ℝ)).indicator
      (fun _ : ℝ => ∫ ω, (U i ω)^2 ∂P)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (μ := (volume : Measure ℝ))
      (s := Ioc (τ i : ℝ) (τ (i+1) : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  simp_rw [itoSourceElementaryIntegrand_second τ hτ U hU2 n]
  refine ⟨integrable_finsetSum (Finset.range n) (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum (Finset.range n) (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le (show (τ i : ℝ) ≤ τ (i+1) from by exact_mod_cast hτ (Nat.le_succ i))]

end
end ProSto.Brownian
