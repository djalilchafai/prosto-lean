import ProSto.Basics.StableUniversalityLacunaryLaw

/-! Actual finite-prefix integrals of the primitive atomic law. All cutoff
and equality events are derived from the explicit support and weights. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

lemma stableUniversalityAtom_pos (k : ℕ) : 0 < stableUniversalityAtom k := pow_pos (by norm_num) _

lemma stableUniversalityAtom_strictMono : StrictMono stableUniversalityAtom :=
  (pow_right_strictMono₀ (by norm_num : (1 : ℝ)<8)).comp
    (pow_right_strictMono₀ (by norm_num : (1 : ℕ)<2))

lemma stableUniversalityPosition_lt (i k : ℕ) :
    stableUniversalityPosition i<stableUniversalityAtom k ↔ i≤k := by
  cases i with
  | zero => simp only [stableUniversalityPosition,stableUniversalityAtom_pos, Nat.zero_le, iff_self]
  | succ i =>
    change stableUniversalityAtom i<stableUniversalityAtom k ↔ i+1≤k
    rw [stableUniversalityAtom_strictMono.lt_iff_lt]
    omega

lemma stableUniversalityPositiveLaw_integral_prefix (f : ℝ → ℝ) (k : ℕ) :
    (∫ x, if x<stableUniversalityAtom k then f x else 0 ∂stableUniversalityPositiveLaw) =
      (15/16)*f 0+∑ j ∈ Finset.range k, stableUniversalityWeight j*f (stableUniversalityAtom j) := by
  rw [stableUniversalityPositiveLaw, integral_sum_dirac (by simp)]
  simp_rw [ENNReal.toReal_ofReal (stableUniversalityMass_nonneg _),smul_eq_mul]
  have he : (∑' n : ℕ, stableUniversalityMass n *
      (if stableUniversalityPosition n<stableUniversalityAtom k then f (stableUniversalityPosition n) else 0)) =
      ∑ n ∈ Finset.range (k+1), stableUniversalityMass n*f (stableUniversalityPosition n) := by
    rw [tsum_eq_sum (s := Finset.range (k+1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [ite_eq_left ((stableUniversalityPosition_lt n k).mpr (by simpa using Finset.mem_range.mp hn))]
    · intro n hn
      rw [ite_eq_right (fun h => hn (Finset.mem_range.mpr (by
        have := (stableUniversalityPosition_lt n k).mp h
        omega))),mul_zero]
  rw [he, Finset.sum_range_succ']
  simp only [stableUniversalityMass,stableUniversalityPosition]
  ring

end ProSto.Basics
