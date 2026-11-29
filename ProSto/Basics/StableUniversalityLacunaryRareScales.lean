import ProSto.Basics.StableUniversalityLacunaryScales

/-! Actual rare-event intensities along a full deterministic sample-size
subsequence. These numerical facts impose no desired limit or normalization
contract on an iid process. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableUniversalitySampleSize (k : ℕ) : ℕ := 16^(2^k)

lemma stableUniversalitySampleSize_pos (k : ℕ) : 0 < stableUniversalitySampleSize k :=
  Nat.pow_pos (by norm_num)

lemma stableUniversalitySampleSize_tendsto : Tendsto stableUniversalitySampleSize atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ)<16)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ)<2))

lemma stableUniversalitySampleSize_tail (k : ℕ) :
    (stableUniversalitySampleSize k : ℝ)*stableUniversalityTail k=1 := by
  simp only [stableUniversalitySampleSize,stableUniversalityTail,stableUniversalityExponent,Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_pow]
  norm_num

lemma stableUniversalitySampleSize_next_tail (k : ℕ) :
    (stableUniversalitySampleSize k : ℝ)*stableUniversalityTail (k+1)=stableUniversalityTail k := by
  rw [stableUniversalityTail_succ,pow_two,←mul_assoc,stableUniversalitySampleSize_tail,one_mul]

lemma stableUniversalitySampleSize_weight (k : ℕ) :
    (stableUniversalitySampleSize k : ℝ)*stableUniversalityWeight k=1-stableUniversalityTail k := by
  rw [stableUniversalityWeight,mul_sub,stableUniversalitySampleSize_tail,stableUniversalitySampleSize_next_tail]

lemma stableUniversalitySampleSize_weight_tendsto :
    Tendsto (fun k => (stableUniversalitySampleSize k : ℝ)*stableUniversalityWeight k) atTop (𝓝 1) := by
  simp_rw [stableUniversalitySampleSize_weight]
  simpa using tendsto_const_nhds.sub stableUniversalityTail_tendsto_zero

lemma stableUniversalitySampleSize_higher_tail_tendsto :
    Tendsto (fun k => (stableUniversalitySampleSize k : ℝ)*stableUniversalityTail (k+1)) atTop (𝓝 0) := by
  simpa only [stableUniversalitySampleSize_next_tail] using stableUniversalityTail_tendsto_zero

end ProSto.Basics
