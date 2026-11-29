import ProSto.Basics.StableUniversalitySmallTruncation
import ProSto.Basics.StableUniversalityLacunaryRareScales

/-! Derived small-jump second-moment rates at actual lacunary sample sizes.
These bounds are for the original explicit law, not supplied remainder inputs. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

lemma stableUniversalitySmall_variance_bound (k : ℕ) :
    (∫ x, (stableUniversalitySmall (k+1) x)^2 ∂stableUniversalityLacunaryLaw)≤
      ((k : ℝ)+1)*(4 : ℝ)^(2^k) := by
  rw [stableUniversalitySmall_second_moment]
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (4 : ℝ)^(2^k) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ stableUniversalityTail j*stableUniversalityAtom j^2 := by
          unfold stableUniversalityWeight
          nlinarith [stableUniversalityTail_pos (j+1),sq_nonneg (stableUniversalityAtom j)]
        _ = (4 : ℝ)^(2^j) := stableUniversalityTail_atom_sq j
        _ ≤ _ := pow_le_pow_right₀ (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by simp

lemma stableUniversalitySampleSize_atom_sq_ratio (k : ℕ) :
    (stableUniversalitySampleSize k : ℝ)/stableUniversalityAtom k^2=(1/4 : ℝ)^(2^k) := by
  simp only [stableUniversalitySampleSize,stableUniversalityAtom,stableUniversalityExponent,Nat.cast_pow,Nat.cast_ofNat]
  rw [←pow_mul,Nat.mul_comm,pow_mul,←div_pow]
  norm_num

lemma stableUniversalitySmall_scaled_variance_bound (k : ℕ) :
    (stableUniversalitySampleSize (k+1) : ℝ)/stableUniversalityAtom (k+1)^2 *
      (∫ x, (stableUniversalitySmall (k+1) x)^2 ∂stableUniversalityLacunaryLaw)≤
      ((k : ℝ)+1)*(1/4 : ℝ)^(2^k) := by
  have h := mul_le_mul_of_nonneg_left (stableUniversalitySmall_variance_bound k)
    (show 0≤(stableUniversalitySampleSize (k+1) : ℝ)/stableUniversalityAtom (k+1)^2 by positivity)
  apply h.trans_eq
  rw [stableUniversalitySampleSize_atom_sq_ratio,pow_succ,pow_mul,pow_two]
  have hc : (1/4 : ℝ)^(2^k)*(4 : ℝ)^(2^k)=1 := by rw [←mul_pow];norm_num
  calc
    _ = ((k : ℝ)+1)*((1/4 : ℝ)^(2^k)*(4 : ℝ)^(2^k))*(1/4 : ℝ)^(2^k) := by ring
    _ = _ := by rw [hc];ring

lemma stableUniversality_polynomial_double_geometric_summable (m : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ)+1)^m*(1/4 : ℝ)^(2^k)) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(1/4 : ℝ)‖<1)).comp_injective
    (pow_right_strictMono₀ (by norm_num : (1 : ℕ)<2)).injective
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ hs
  intro k
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show k+1≤2^k from Nat.lt_two_pow_self)

lemma stableUniversalitySmall_chebyshev_rate :
    Tendsto (fun k : ℕ => ((k : ℝ)+1)^2 *
      ((stableUniversalitySampleSize (k+1) : ℝ)/stableUniversalityAtom (k+1)^2) *
      (∫ x, (stableUniversalitySmall (k+1) x)^2 ∂stableUniversalityLacunaryLaw)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun k => by positivity)) _
    (stableUniversality_polynomial_double_geometric_summable 3).tendsto_atTop_zero
  apply Eventually.of_forall
  intro k
  have h := mul_le_mul_of_nonneg_left (stableUniversalitySmall_scaled_variance_bound k)
    (sq_nonneg ((k : ℝ)+1))
  convert h using 1 <;> ring

end ProSto.Basics
