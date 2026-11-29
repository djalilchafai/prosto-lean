import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Scalar Gaussian characteristic functions, including affine combinations
of independent Gaussian inputs with arbitrary means and variances. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

theorem source_scalar_normal_characteristic (m σ t : ℝ) :
    charFun (gaussianReal m (σ ^ 2).toNNReal) t =
      Complex.exp (t*m*Complex.I - t^2*(σ:ℂ)^2/2) := by
  rw [charFun_gaussianReal]
  congr 1
  simp only [Real.coe_toNNReal _ (sq_nonneg _),Complex.ofReal_pow]
  ring

theorem source_affine_independent_scalar_characteristic {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι → Ω → ℝ)
    (m : ι → ℝ) (v : ι → ℝ≥0) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal (m i) (v i)) P) (b : ℝ) (a : ι → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => b + ∑ i, a i * Z i ω)) t =
      Complex.exp (t*(b + ∑ i, a i * m i : ℝ)*Complex.I -
        (∑ i, (a i)^2 * (v i:ℝ) : ℝ) * (t:ℂ)^2/2) := by
  let Y := fun i ω => a i * Z i ω
  have hY (i) := gaussianReal_const_mul (hZ i) (a i)
  have hInd : iIndepFun Y P := hi.comp (fun i x => a i * x) (by intro i; fun_prop)
  have hm (i) : AEMeasurable (Y i) P := (hY i).aemeasurable
  have hs : AEMeasurable (fun ω => ∑ i, Y i ω) P := Finset.aemeasurable_fun_sum _ fun i _ => hm i
  change charFun (P.map ((b + ·) ∘ (fun ω => ∑ i, Y i ω))) t = _
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_add b).aemeasurable hs, charFun_map_const_add,
    hInd.charFun_map_fun_sum_eq_prod hm, Finset.prod_apply]
  simp_rw [show ∀ i, P.map (Y i) = _ from fun i => (hY i).map_eq, charFun_gaussianReal]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [show inner ℝ b t = t * b by simp]
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  push_cast
  simp only [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_mul]
  ring_nf
  simp only [Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end ProSto.Gaussian
