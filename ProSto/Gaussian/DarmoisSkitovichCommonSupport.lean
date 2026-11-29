import ProSto.Gaussian.DarmoisSkitovichLocalLogEquation
import ProSto.Gaussian.DarmoisSkitovichLogModulusRegularity

/-! The actual local log equation restricted to the coordinates with
nonzero coefficient product, exactly as in `ch-gaussiennes.tex:398–399`.
No all-coefficients-nonzero premise is introduced. Prerequisite only. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichCommonSupport {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => a i * b i ≠ 0)

theorem darmoisSkitovich_log_residual_zero_of_coefficient_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b s t : ℝ) (h : a*b = 0) :
    darmoisSkitovichLogModulus μ (a*s+b*t) -
      darmoisSkitovichLogModulus μ (a*s) - darmoisSkitovichLogModulus μ (b*t) = 0 := by
  rcases mul_eq_zero.mp h with rfl | rfl <;>
    simp [darmoisSkitovichLogModulus_zero]

theorem darmoisSkitovich_actual_common_support_log_equation {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0),
      (∑ i ∈ darmoisSkitovichCommonSupport a b,
        darmoisSkitovichLogModulus (P.map (X i)) (a i*z.1+b i*z.2)) =
      (∑ i ∈ darmoisSkitovichCommonSupport a b,
        darmoisSkitovichLogModulus (P.map (X i)) (a i*z.1)) +
      (∑ i ∈ darmoisSkitovichCommonSupport a b,
        darmoisSkitovichLogModulus (P.map (X i)) (b i*z.2)) := by
  classical
  letI (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).mpr inferInstance
  filter_upwards [darmoisSkitovich_actual_local_log_equation P X hm hi a b hab]
    with z he
  let F (i : ι) := darmoisSkitovichLogModulus (P.map (X i)) (a i*z.1+b i*z.2) -
    darmoisSkitovichLogModulus (P.map (X i)) (a i*z.1) -
    darmoisSkitovichLogModulus (P.map (X i)) (b i*z.2)
  have hsum : (∑ i ∈ darmoisSkitovichCommonSupport a b, F i) = ∑ i, F i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hnot
    have hz : a i*b i = 0 := by
      by_contra hz
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩)
    exact darmoisSkitovich_log_residual_zero_of_coefficient_zero _ _ _ _ _ hz
  have hzero : (∑ i ∈ darmoisSkitovichCommonSupport a b, F i) = 0 := by
    rw [hsum]
    simp only [F, Finset.sum_sub_distrib]
    linarith
  simp only [F, Finset.sum_sub_distrib] at hzero
  linarith

end ProSto.Gaussian
