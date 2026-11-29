import ProSto.Basics.StableLevyOriginalFiniteWindowProbability
import Mathlib.Order.Interval.Finset.Nat

/-! An explicit original-index window contains every deterministic jump
within delta of the terminal time. Its cardinality is bounded by
2*n*delta+3, including floor and endpoint corrections. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalBoundaryIndexWindow (n : ℕ) (T δ : ℝ) : Finset ℕ :=
  Finset.Ico (⌊(n : ℝ)*(T-δ)⌋₊-1) (⌊(n : ℝ)*(T+δ)⌋₊+1)

theorem stableLevyOriginalBoundaryIndexWindow_contains (n : ℕ) (hn : 0 < n)
    (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (j : ℕ)
    (hj : |((j : ℝ)+1)/(n : ℝ)-T| ≤ δ) : j ∈ stableLevyOriginalBoundaryIndexWindow n T δ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo : (n : ℝ)*(T-δ) ≤ (j : ℝ)+1 := by
    have hh := neg_le_of_abs_le hj
    rw [mul_comm (n : ℝ)]
    apply (le_div_iff₀ hnR).mp
    nlinarith
  have hhi : (j : ℝ)+1 ≤ (n : ℝ)*(T+δ) := by
    have hh := le_of_abs_le hj
    rw [mul_comm (n : ℝ)]
    apply (div_le_iff₀ hnR).mp
    nlinarith
  have hlNat : ⌊(n : ℝ)*(T-δ)⌋₊ ≤ j+1 := by
    by_cases hx : 0 ≤ (n : ℝ)*(T-δ)
    · have hh := (Nat.floor_le hx).trans hlo
      exact_mod_cast hh
    · simp only [Nat.floor_eq_zero.mpr (lt_of_lt_of_le (lt_of_not_ge hx) (by norm_num : (0 : ℝ) ≤ 1))]
      omega
  have huNat : j+1 ≤ ⌊(n : ℝ)*(T+δ)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ (n : ℝ)*(T+δ))).mpr
    simpa only [Nat.cast_add,Nat.cast_one] using hhi
  simp only [stableLevyOriginalBoundaryIndexWindow,Finset.mem_Ico]
  omega

theorem stableLevyOriginalBoundaryIndexWindow_card (n : ℕ) (T δ : ℝ)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    ((stableLevyOriginalBoundaryIndexWindow n T δ).card : ℝ) ≤ 2*(n : ℝ)*δ+3 := by
  let L := ⌊(n : ℝ)*(T-δ)⌋₊-1
  let U := ⌊(n : ℝ)*(T+δ)⌋₊+1
  have hLU : L ≤ U := by
    have hm : ⌊(n : ℝ)*(T-δ)⌋₊ ≤ ⌊(n : ℝ)*(T+δ)⌋₊ := Nat.floor_mono (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    dsimp only [L,U]
    omega
  have hU : (U : ℝ) ≤ (n : ℝ)*(T+δ)+1 := by
    have hh := Nat.floor_le (by positivity : 0 ≤ (n : ℝ)*(T+δ))
    dsimp only [U]
    push_cast
    linarith
  have hL : (n : ℝ)*(T-δ)-2 ≤ (L : ℝ) := by
    have hh := Nat.lt_floor_add_one ((n : ℝ)*(T-δ))
    by_cases hm : ⌊(n : ℝ)*(T-δ)⌋₊ = 0
    · dsimp only [L]
      rw [hm,Nat.zero_sub,Nat.cast_zero]
      rw [hm,Nat.cast_zero] at hh
      linarith
    · have h1 : 1 ≤ ⌊(n : ℝ)*(T-δ)⌋₊ := Nat.one_le_iff_ne_zero.mpr hm
      dsimp only [L]
      rw [Nat.cast_sub h1,Nat.cast_one]
      linarith
  change ((Finset.Ico L U).card : ℝ) ≤ _
  rw [Nat.card_Ico,Nat.cast_sub hLU]
  nlinarith

end ProSto.Basics
