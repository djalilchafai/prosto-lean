import ProSto.Martingales.ContinuousLocalPhysicalDyadicCell
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Function.Floor

/-! Actual past-held dyadic approximations of any strongly adapted real
process are progressively measurable on the original filtration. The proof
uses a finite measurable partition on every finite horizon, without any
raw continuity, completeness or joint-measurability input contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_pastStep {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  M (continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n t)) ω

 lemma continuousLocal_pastStep_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    continuousLocal_pastStep M n 0 ω=M 0 ω := by
  simp [continuousLocal_pastStep,continuousLocal_physicalDyadicCell,
    continuousLocal_physicalDyadicTime_zero]

 theorem continuousLocal_pastStep_progressive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M) (n : ℕ) :
    IsStronglyProgressive F (continuousLocal_pastStep M n) := by
  classical
  intro T
  let N := continuousLocal_physicalDyadicCell n T
  have hcoeff (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      StronglyMeasurable[F T] (M (continuousLocal_physicalDyadicTime n i)) := by
    apply (hm _).mono (F.mono ?_)
    exact (continuousLocal_physicalDyadicTime_mono n
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (continuousLocal_physicalDyadicCell_bounds n T).1
  letI : MeasurableSpace Ω := F T
  have hcell : Measurable (fun p : Iic T × Ω => continuousLocal_physicalDyadicCell n p.1) := by
    unfold continuousLocal_physicalDyadicCell
    fun_prop
  have hterm (i : ℕ) (hi : i ∈ Finset.range (N+1)) : StronglyMeasurable
      (fun p : Iic T × Ω => if continuousLocal_physicalDyadicCell n p.1=i then
        M (continuousLocal_physicalDyadicTime n i) p.2 else 0) := by
    exact (((hcoeff i hi).measurable.comp measurable_snd).ite
      (measurableSet_eq_fun hcell measurable_const) measurable_const).stronglyMeasurable
  have hsum := Finset.stronglyMeasurable_fun_sum (Finset.range (N+1)) hterm
  convert hsum using 1
  funext p
  let j := continuousLocal_physicalDyadicCell n (p.1 : ℝ≥0)
  have hj : j ≤ N := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (show ((p.1 : ℝ≥0) : ℝ) ≤ (T : ℝ) from p.1.prop) (by positivity))
  have hmem : j ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  symm
  change (∑ i ∈ Finset.range (N+1), if j=i then
    M (continuousLocal_physicalDyadicTime n i) p.2 else 0)=M (continuousLocal_physicalDyadicTime n j) p.2
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [Ne.symm hij]
  · intro hnot
    exact False.elim (hnot hmem)

end
end ProSto.Martingales
