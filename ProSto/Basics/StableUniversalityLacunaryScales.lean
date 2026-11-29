import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Primitive lacunary scales for the English D05atomic3 investigation
(ch-brownien-en.tex 186–189). These are only prerequisites, not a claimed
counterexample to all stable domains of attraction. The qualified French
ch-brownien.tex 194–197 and accepted stable companions remain unchanged. -/
open Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

def stableUniversalityExponent (k : ℕ) : ℕ := 2^k

def stableUniversalityAtom (k : ℕ) : ℝ := 8^(stableUniversalityExponent k)

def stableUniversalityTail (k : ℕ) : ℝ := (1/16)^(stableUniversalityExponent k)

def stableUniversalityWeight (k : ℕ) : ℝ :=
  stableUniversalityTail k-stableUniversalityTail (k+1)

lemma stableUniversalityTail_pos (k : ℕ) : 0 < stableUniversalityTail k := by
  exact pow_pos (by norm_num) _

lemma stableUniversalityTail_le_one (k : ℕ) : stableUniversalityTail k ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma stableUniversalityTail_succ (k : ℕ) :
    stableUniversalityTail (k+1)=stableUniversalityTail k^2 := by
  simp only [stableUniversalityTail,stableUniversalityExponent,pow_succ, pow_mul]

lemma stableUniversalityWeight_nonneg (k : ℕ) : 0 ≤ stableUniversalityWeight k := by
  rw [stableUniversalityWeight, stableUniversalityTail_succ]
  nlinarith [stableUniversalityTail_pos k, stableUniversalityTail_le_one k]

lemma stableUniversalityTail_tendsto_zero : Tendsto stableUniversalityTail atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)≤1/16) (by norm_num)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ)<2))

lemma stableUniversalityWeight_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, stableUniversalityWeight k = 1/16-stableUniversalityTail n := by
  induction n with
  | zero => norm_num [stableUniversalityTail,stableUniversalityExponent]
  | succ n hn => rw [Finset.sum_range_succ,hn,stableUniversalityWeight];ring

lemma stableUniversalityWeight_hasSum : HasSum stableUniversalityWeight (1/16) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg stableUniversalityWeight_nonneg _).mpr
  simp_rw [stableUniversalityWeight_sum]
  simpa using tendsto_const_nhds.sub stableUniversalityTail_tendsto_zero

lemma stableUniversalityTail_atom (k : ℕ) :
    stableUniversalityTail k*stableUniversalityAtom k=(1/2 : ℝ)^(2^k) := by
  unfold stableUniversalityTail stableUniversalityAtom stableUniversalityExponent
  rw [←mul_pow]
  norm_num

lemma stableUniversalityTail_atom_sq (k : ℕ) :
    stableUniversalityTail k*stableUniversalityAtom k^2=(4 : ℝ)^(2^k) := by
  unfold stableUniversalityTail stableUniversalityAtom stableUniversalityExponent
  rw [←pow_mul, Nat.mul_comm, pow_mul, ←mul_pow]
  norm_num

lemma stableUniversalityTail_atom_summable :
    Summable (fun k => stableUniversalityTail k*stableUniversalityAtom k) := by
  simp_rw [stableUniversalityTail_atom]
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg (by norm_num) _) _
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/2 : ℝ)|<1))
  intro k
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact (show k < 2^k from Nat.lt_two_pow_self).le

lemma stableUniversalityTail_atom_sq_tendsto :
    Tendsto (fun k => stableUniversalityTail k*stableUniversalityAtom k^2) atTop atTop := by
  simp_rw [stableUniversalityTail_atom_sq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<4)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ)<2))

end ProSto.Basics
