import ProSto.Gaussian.DarmoisSkitovichGroupCharacteristic
import ProSto.Gaussian.CramerGaussianIndependentSummands

/-! Recovery of each coordinate from the actual weighted group sum through
independent Gaussian decomposition. This is an intermediate implication,
not the unrestricted source theorem: the grouped Gaussian property is
still to be derived by the probability characterization. -/
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_coordinate_of_gaussian_group {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ) (r : ℝ) (i : ι)
    (hir : i ∈ darmoisSkitovichRatioFiber a b r)
    (hg : HasGaussianLaw (darmoisSkitovichGroupVariable a b X r) P) :
    HasGaussianLaw (X i) P := by
  classical
  let s := darmoisSkitovichRatioFiber a b r
  let Y : ι → Ω → ℝ := fun j ω => b j*X j ω
  have hmY (j : ι) : AEMeasurable (Y j) P := (hm j).const_mul (b j)
  have hiY : iIndepFun Y P :=
    hi.comp (fun (j : ι) (x : ℝ) => b j*x) (fun _ => by fun_prop)
  have hj : IndepFun (Y i) (fun ω => ∑ j ∈ s.erase i, Y j ω) P := by
    convert (hiY.indepFun_finsetSum_of_notMem₀ hmY (Finset.notMem_erase i s)).symm using 1
    ext ω
    simp only [Finset.sum_apply]
  have hrest : AEMeasurable (fun ω => ∑ j ∈ s.erase i, Y j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ => hmY j
  have hsum : HasGaussianLaw (fun ω => Y i ω+∑ j ∈ s.erase i, Y j ω) P := by
    apply hg.congr
    exact Filter.Eventually.of_forall fun ω => by
      exact (Finset.add_sum_erase s (fun j => Y j ω) hir).symm
  have hYi := (cramerGaussian_independent_summands (hmY i) hrest hj hsum).1
  have hb : b i ≠ 0 := (darmoisSkitovich_fiber_coefficient a b r i hir).2.2
  have hscaled := hYi.fun_smul (b i)⁻¹
  simpa only [Y,smul_eq_mul,inv_mul_cancel_left₀ hb] using hscaled

end ProSto.Gaussian
