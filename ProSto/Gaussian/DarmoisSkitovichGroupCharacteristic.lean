import ProSto.Gaussian.DarmoisSkitovichGroupFunctionalEquation

/-! Actual grouped random variables and their characteristic functions on
the original space. The group logarithmic modulus is identified locally
from actual independence and factorization, including atomic laws. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichGroupVariable {ι Ω : Type*} [Fintype ι]
    (a b : ι → ℝ) (X : ι → Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ darmoisSkitovichRatioFiber a b r, b i*X i ω

theorem darmoisSkitovichGroupVariable_aemeasurable {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    (a b : ι → ℝ) (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P) (r : ℝ) :
    AEMeasurable (darmoisSkitovichGroupVariable a b X r) P :=
  Finset.aemeasurable_fun_sum _ fun i _ => (hm i).const_mul (b i)

theorem darmoisSkitovich_finset_linear_charFun {ι Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (s : Finset ι) (b : ι → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i ∈ s, b i*X i ω)) t =
      ∏ i ∈ s, charFun (P.map (X i)) (b i*t) := by
  classical
  let Y : ι → Ω → ℝ := fun i ω => b i*X i ω
  have hY : iIndepFun Y P := hi.comp (fun (i : ι) (x : ℝ) => b i*x) (fun _ => by fun_prop)
  have he := congrFun ((hY.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (hm i).const_mul (b i))) t
  rw [he]
  simp only [Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Y,smul_eq_mul] using charFun_map_smul_comp (hm i) (b i) t

theorem darmoisSkitovich_group_logModulus_eventually {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ) (r : ℝ) :
    (fun t => darmoisSkitovichLogModulus (P.map (darmoisSkitovichGroupVariable a b X r)) t)
      =ᶠ[𝓝 0] darmoisSkitovichGroupProfile a b
        (fun i => darmoisSkitovichLogModulus (P.map (X i))) r := by
  classical
  letI (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).mpr inferInstance
  have hne (i : ι) : ∀ᶠ t in 𝓝 (0:ℝ), charFun (P.map (X i)) (b i*t) ≠ 0 := by
    have hc : Continuous (fun t : ℝ => b i*t) := by fun_prop
    have ht : Tendsto (fun t : ℝ => b i*t) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
    exact ht.eventually (darmoisSkitovich_charFun_eventually_ne_zero (P.map (X i)))
  filter_upwards [eventually_all.mpr hne] with t ht
  unfold darmoisSkitovichLogModulus darmoisSkitovichGroupProfile darmoisSkitovichGroupVariable
  rw [darmoisSkitovich_finset_linear_charFun P X hm hi,norm_prod,
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (ht i))]

end ProSto.Gaussian
