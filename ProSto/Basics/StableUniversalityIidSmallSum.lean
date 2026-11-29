import Mathlib.Probability.HasLaw
import ProSto.Basics.StableUniversalitySmallTruncation
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integrable

/-! Actual finite sums of the derived small truncations on arbitrary original
spaces: L2, mean zero and exact second moments follow from primitive iid data. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P)

def stableUniversalitySmallSum (k n : ℕ) : Ω → ℝ :=
  ∑ i ∈ Finset.range n, (stableUniversalitySmall k) ∘ X i

include hl in
lemma stableUniversalitySmallSum_memLp (k n : ℕ) :
    MemLp (stableUniversalitySmallSum X k n) 2 P := by
  have he : stableUniversalitySmallSum X k n=(fun ω => ∑ i ∈ Finset.range n,
      ((stableUniversalitySmall k) ∘ X i) ω) := by
    funext ω
    simp only [stableUniversalitySmallSum,Finset.sum_apply]
  rw [he]
  exact memLp_finsetSum (Finset.range n) (fun i _ => (hl i).memLp_comp (stableUniversalitySmall_memLp _ k 2))

include hi hl in
lemma stableUniversalitySmallSum_second (k n : ℕ) :
    (∫ ω, (stableUniversalitySmallSum X k n ω)^2 ∂P)=
      (n : ℝ)*(∫ x, (stableUniversalitySmall k x)^2 ∂stableUniversalityLacunaryLaw) := by
  have hY (i : ℕ) : MemLp ((stableUniversalitySmall k) ∘ X i) 2 P :=
    (hl i).memLp_comp (stableUniversalitySmall_memLp _ k 2)
  have hm (i : ℕ) : (∫ ω, ((stableUniversalitySmall k) ∘ X i) ω ∂P)=0 :=
    ((hl i).integral_comp (stableUniversalitySmall_measurable k).aestronglyMeasurable).trans
      (stableUniversalitySmall_centered k)
  have hiY : iIndepFun (fun i => (stableUniversalitySmall k) ∘ X i) P :=
    hi.comp (fun _ => stableUniversalitySmall k) (fun _ => stableUniversalitySmall_measurable k)
  have hvY (i : ℕ) : Var[(stableUniversalitySmall k) ∘ X i;P]=
      ∫ x, (stableUniversalitySmall k x)^2 ∂stableUniversalityLacunaryLaw := by
    rw [variance_eq_sub (hY i)]
    simp only [Pi.pow_apply,hm,zero_pow (by norm_num : (2 : ℕ)≠0),sub_zero]
    exact (hl i).integral_comp ((stableUniversalitySmall_measurable k).pow_const 2).aestronglyMeasurable
  have hv := IndepFun.variance_sum (s := Finset.range n) (fun i _ => hY i)
    (fun i _ j _ hij => hiY.indepFun hij)
  simp_rw [hvY] at hv
  have hmean : (∫ ω, stableUniversalitySmallSum X k n ω ∂P)=0 := by
    simp only [stableUniversalitySmallSum,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp only [hm,Finset.sum_const_zero]
  have hs := variance_eq_sub (stableUniversalitySmallSum_memLp P X hl k n)
  change Var[(∑ i ∈ Finset.range n, (stableUniversalitySmall k) ∘ X i);P]=_ at hs
  rw [hv] at hs
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  rw [hmean] at hs
  simp only [zero_pow (by norm_num : (2 : ℕ)≠0),sub_zero,Pi.pow_apply] at hs
  exact hs.symm

end ProSto.Basics
