import ProSto.Martingales.MartingaleCltCharacteristicRemainder
import ProSto.Martingales.MartingaleCltConditionalTails
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Active `tlcmart`: derive the sum of expected conditional exponential
remainders from the actual conditional Lindeberg tails. This does not assume
a remainder estimate or a characteristic-function limit. -/
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleCltCharacteristicRemainder_integrable (f : Ω → ℝ)
    (hfm : Measurable f) (hf2 : MemLp f 2 P) (t : ℝ) :
    Integrable (fun ω => martingaleCltCharacteristicRemainder t (f ω)) P := by
  have hm : Measurable (fun ω => martingaleCltCharacteristicRemainder t (f ω)) := by
    unfold martingaleCltCharacteristicRemainder
    fun_prop
  have hi : Integrable (fun ω => 2+|t| * |f ω|+(t^2/2)*(f ω)^2) P :=
    ((integrable_const (2 : ℝ)).add ((hf2.integrable (by norm_num)).norm.const_mul |t|)).add
      (hf2.integrable_sq.const_mul (t^2/2))
  exact hi.mono' hm.aestronglyMeasurable (.of_forall fun ω =>
    martingaleClt_characteristic_coarse_remainder t (f ω))

def martingaleCltConditionalRemainder (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (t : ℝ) (k : ℕ) : Ω → ℂ :=
  P[(fun ω => martingaleCltCharacteristicRemainder t (X k ω)) | ℱ k]

theorem martingaleCltConditionalRemainder_integral_bound
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (t δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) (k : ℕ) :
    (∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) ≤
      (|t|^3*Real.exp |t|)*δ*(∫ ω, martingaleCltConditionalVariance P ℱ X k ω ∂P) +
      (2/δ^2+|t|/δ+t^2/2)*(∫ ω, martingaleCltConditionalTail P ℱ X δ k ω ∂P) := by
  let A := (|t|^3*Real.exp |t|)*δ
  let B := 2/δ^2+|t|/δ+t^2/2
  have hR := martingaleCltCharacteristicRemainder_integrable P (X k) (hXm k) (hX2 k) t
  have htail := martingaleCltTailSquare_integrable P (X k) (hXm k) (hX2 k) δ
  have hu : Integrable (fun ω => A*(X k ω)^2 + B*martingaleCltTailSquare δ (X k ω)) P :=
    ((hX2 k).integrable_sq.const_mul A).add (htail.const_mul B)
  have hi : (∫ ω, ‖martingaleCltCharacteristicRemainder t (X k ω)‖ ∂P) ≤
      ∫ ω, A*(X k ω)^2 + B*martingaleCltTailSquare δ (X k ω) ∂P := by
    apply integral_mono_ae hR.norm hu
    exact .of_forall fun ω => martingaleClt_characteristic_remainder_bound t (X k ω) δ hδ hδone
  have hv : (∫ ω, martingaleCltConditionalVariance P ℱ X k ω ∂P) =
      ∫ ω, (X k ω)^2 ∂P := integral_condExp (ℱ.le k)
  have hl : (∫ ω, martingaleCltConditionalTail P ℱ X δ k ω ∂P) =
      ∫ ω, martingaleCltTailSquare δ (X k ω) ∂P := integral_condExp (ℱ.le k)
  apply (integral_norm_condExp_le (μ := P) (m := ℱ k)
    (fun ω => martingaleCltCharacteristicRemainder t (X k ω))).trans
  rw [hv,hl]
  apply hi.trans_eq
  rw [integral_add ((hX2 k).integrable_sq.const_mul A) (htail.const_mul B),
    integral_const_mul,integral_const_mul]

theorem martingaleCltConditionalRemainder_sum_bound
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (t δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) ≤
      (|t|^3*Real.exp |t|)*δ*(∫ ω, martingaleCltPrefix
        (fun k => martingaleCltConditionalVariance P ℱ X k ω) n ∂P) +
      (2/δ^2+|t|/δ+t^2/2)*(∫ ω, martingaleCltPrefix
        (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n ∂P) := by
  apply (Finset.sum_le_sum (s := Finset.range n) (fun k _ =>
    martingaleCltConditionalRemainder_integral_bound P ℱ X hXm hX2 t δ hδ hδone k)).trans_eq
  have hv : (∫ ω, martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ X k ω) n ∂P) =
      ∑ k ∈ Finset.range n, ∫ ω, martingaleCltConditionalVariance P ℱ X k ω ∂P :=
    integral_finsetSum _ (fun _ _ => integrable_condExp)
  have hl : (∫ ω, martingaleCltPrefix
      (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n ∂P) =
      ∑ k ∈ Finset.range n, ∫ ω, martingaleCltConditionalTail P ℱ X δ k ω ∂P :=
    integral_finsetSum _ (fun _ _ => integrable_condExp)
  rw [hv,hl]
  simp only [Finset.sum_add_distrib,Finset.mul_sum]

end ProSto.Martingales
