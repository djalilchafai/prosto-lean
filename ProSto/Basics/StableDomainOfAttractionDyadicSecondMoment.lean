import ProSto.Basics.StableDomainOfAttractionTailSquareGrowth
import ProSto.Basics.StableDomainOfAttractionTruncatedCentering

/-! A pointwise dyadic-shell bound for the actual truncated square. Its
subsequent integral bounds need no moment of the original law. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableDomainDyadicSquareShell (R R₀ : ℝ) (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if R₀ ≤ R/(2 : ℝ)^(k+1) ∧ R/(2 : ℝ)^(k+1) < |x| then
    ENNReal.ofReal ((R/(2 : ℝ)^k)^2) else 0

theorem stableDomainDyadicSquareShell_measurable (R R₀ : ℝ) (k : ℕ) :
    Measurable (stableDomainDyadicSquareShell R R₀ k) := by
  unfold stableDomainDyadicSquareShell
  apply Measurable.ite (by measurability) <;> exact measurable_const

theorem stableDomain_truncated_square_dyadic_bound (R R₀ x : ℝ)
    (hR : 0 < R) (hR₀ : 0 < R₀) :
    ENNReal.ofReal ((stableDomainTruncate R x)^2) ≤
      ENNReal.ofReal (4*R₀^2)+∑' k : ℕ, stableDomainDyadicSquareShell R R₀ k x := by
  by_cases hx : |x| ≤ R
  · rw [stableDomainTruncate,ite_eq_left hx]
    by_cases hc : |x| ≤ 2*R₀
    · have hs : x^2 ≤ 4*R₀^2 := by nlinarith [sq_abs x,abs_nonneg x]
      exact (ENNReal.ofReal_le_ofReal hs).trans le_self_add
    · have hx0 : 0 < |x| := lt_trans (by positivity : 0 < 2*R₀) (lt_of_not_ge hc)
      obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one
        (div_pos hx0 hR) ((div_le_one hR).mpr hx)
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
      have he (j : ℕ) : (1/2 : ℝ)^j*R = R/(2 : ℝ)^j := by
        rw [div_pow,one_pow]
        ring
      have hlo' : R/(2 : ℝ)^(k+1) < |x| := by
        have hh := (lt_div_iff₀ hR).mp hlo
        rwa [he] at hh
      have hhi' : |x| ≤ R/(2 : ℝ)^k := by
        have hh := (div_le_iff₀ hR).mp hhi
        rwa [he] at hh
      have hhalf : R/(2 : ℝ)^k = 2*(R/(2 : ℝ)^(k+1)) := by
        rw [pow_succ]
        field_simp
      have hlarge : R₀ ≤ R/(2 : ℝ)^(k+1) := by
        rw [hhalf] at hhi'
        linarith [lt_of_not_ge hc]
      have hs : x^2 ≤ (R/(2 : ℝ)^k)^2 := by
        nlinarith [sq_abs x,abs_nonneg x]
      have hk : ENNReal.ofReal (x^2) ≤ stableDomainDyadicSquareShell R R₀ k x := by
        rw [stableDomainDyadicSquareShell,ite_eq_left ⟨hlarge,hlo'⟩]
        exact ENNReal.ofReal_le_ofReal hs
      have ht : stableDomainDyadicSquareShell R R₀ k x ≤
          ∑' j : ℕ, stableDomainDyadicSquareShell R R₀ j x :=
        ENNReal.le_tsum (f := fun j : ℕ => stableDomainDyadicSquareShell R R₀ j x) k
      exact hk.trans (ht.trans le_add_self)
  · rw [stableDomainTruncate,ite_eq_right hx,zero_pow (by norm_num),ENNReal.ofReal_zero]
    exact bot_le

end ProSto.Basics
