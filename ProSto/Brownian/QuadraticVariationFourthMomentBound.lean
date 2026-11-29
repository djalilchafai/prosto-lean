import ProSto.Brownian.QuadraticVariationSecondMomentToL2
import Mathlib.MeasureTheory.Function.L2Space

/-! The French non-Gaussian QV proof: finite fourth moments justify the square
expansion, and independence removes cross terms in the centered error. No
Gaussian law or desired QV limit is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ProSto.Brownian

theorem qv_memLp_four_iff_fourth_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hm : AEStronglyMeasurable X P) :
    MemLp X 4 P ↔ Integrable (fun ω => |X ω|^4) P := by
  constructor
  · intro h
    simpa only [Real.norm_eq_abs] using h.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
  · intro h
    have hf : MemLp (fun ω => ‖X ω‖^(4:ℝ)) 1 P := by
      rw [memLp_one_iff_integrable]
      simpa only [Real.norm_eq_abs,Real.rpow_ofNat] using h
    apply (memLp_norm_rpow_iff (μ := P) (p := (4:ℝ≥0∞)) (q := (4:ℝ≥0∞)) hm (by norm_num) (by norm_num)).mp
    have h44 : (4:ℝ≥0∞)/4=1 := ENNReal.div_self (by norm_num) (by norm_num)
    simpa only [h44,ENNReal.toReal_ofNat] using hf

theorem qv_square_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 4 P) : MemLp (fun ω => |X ω|^2) 2 P := by
  apply (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.norm.pow 2)).mpr
  have hh := hX.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
  convert hh using 1
  funext ω
  simp only [Real.norm_eq_abs,Pi.pow_apply]
  ring

theorem qv_fourthMoment_centered_error_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (h4 : ∀ i, MemLp (X i) 4 P)
    (m : ι → ℝ) (hsq : ∀ i, (∫ ω,|X i ω|^2 ∂P)=m i) :
    MemLp (fun ω => (∑ i,|X i ω|^2)-(∑ i,m i)) 2 P ∧
    (∫ ω,((∑ i,|X i ω|^2)-(∑ i,m i))^2 ∂P) ≤ ∑ i,∫ ω,|X i ω|^4 ∂P := by
  classical
  let Y : ι → Ω → ℝ := fun i ω => |X i ω|^2
  have hY (i : ι) : MemLp (Y i) 2 P := qv_square_memLp_two (h4 i)
  have hS : MemLp (∑ i,Y i) 2 P := by
    have he : (∑ i,Y i) = fun ω => ∑ i,Y i ω := by funext ω;simp
    rw [he]
    exact memLp_finsetSum _ (fun i _ => hY i)
  have hInt (i : ι) : Integrable (Y i) P := (hY i).integrable (by norm_num)
  have hMean : (∫ ω,(∑ i,Y i) ω ∂P) = ∑ i,m i := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    exact Finset.sum_congr rfl (fun i _ => hsq i)
  have hVar : Var[∑ i,Y i;P] ≤ ∑ i,∫ ω,|X i ω|^4 ∂P := by
    have hInd : iIndepFun Y P := hi.comp (fun _ x => |x|^2) (fun _ => by fun_prop)
    rw [IndepFun.variance_sum (fun i _ => hY i) (fun i _ j _ hij => hInd.indepFun hij)]
    apply Finset.sum_le_sum
    intro i _
    have hv := variance_eq_sub (hY i)
    rw [hv]
    have he : (fun ω => Y i ω^2) = (fun ω => |X i ω|^4) := by funext ω;dsimp [Y];ring
    change (∫ ω,Y i ω^2 ∂P)-(∫ ω,Y i ω ∂P)^2 ≤ _
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  refine ⟨?_,?_⟩
  · convert hS.sub (memLp_const (∑ i,m i)) using 1
    funext ω
    simp [Y,Finset.sum_apply]
  · have hv := variance_eq_integral (μ := P) hS.aemeasurable
    rw [hMean] at hv
    simpa only [Y,Finset.sum_apply] using hv.symm.le.trans hVar

end ProSto.Brownian
