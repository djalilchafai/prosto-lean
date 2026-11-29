import ProSto.Poisson.CountableExponentialClockReindex
import ProSto.Poisson.CountableExponentialClockSectionIntegral

/-!
# Evaluation of the countable section

Source: `exp-compet`, `ch-poisson.tex`, lines 1853–1867. This module connects
the survival probability product in the measure section to the finite-product
limit used by the analytic section calculation.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- The infinite product of exponential survival tails is the ENNReal image
of the real limiting finite-product expression. -/
theorem exponential_tail_tprod_eq_ofReal
    (rates : ℕ → ℝ) (x : ℝ)
    (hrates : ∀ i, 0 ≤ rates i) (hsummable : Summable rates)
    (hx : 0 ≤ x) :
    ∏' i, ENNReal.ofReal (Real.exp (-rates i * x)) =
      ENNReal.ofReal (Real.exp (-(∑' i, rates i) * x)) := by
  have hleOne (i : ℕ) : ENNReal.ofReal (Real.exp (-rates i * x)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg (hrates i) hx]
  rw [ENNReal.tprod_eq_iInf_prod hleOne]
  have hfinite (n : ℕ) :
      (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-rates i * x))) =
        ENNReal.ofReal (∏ i ∈ Finset.range n, Real.exp (-rates i * x)) := by
    rw [ENNReal.ofReal_prod_of_nonneg]
    intro i hi
    exact (Real.exp_pos _).le
  have hInf :
      (⨅ s : Finset ℕ, ∏ i ∈ s, ENNReal.ofReal (Real.exp (-rates i * x))) =
        ⨅ n, ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-rates i * x)) := by
    apply le_antisymm
    · refine le_iInf fun n => ?_
      exact iInf_le_of_le (Finset.range n)
        (le_of_eq rfl)
    · refine le_iInf fun s => ?_
      by_cases hs : s.Nonempty
      · let n := s.max' hs + 1
        have hsub : s ⊆ Finset.range n := by
          intro i hi
          simp only [Finset.mem_range]
          exact Nat.lt_succ_of_le (Finset.le_max' s i hi)
        have hprod := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
          (fun i hi => by positivity)
          (fun i hi hnot => hleOne i)
        exact le_trans (iInf_le_of_le n le_rfl) hprod
      · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        calc
          (⨅ n, ∏ i ∈ Finset.range n,
              ENNReal.ofReal (Real.exp (-rates i * x))) ≤
              ∏ i ∈ Finset.range 0, ENNReal.ofReal (Real.exp (-rates i * x)) :=
            iInf_le_of_le 0 le_rfl
          _ = 1 := by simp
  rw [hInf]
  calc
    (⨅ n, ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-rates i * x))) =
        ⨅ n, ENNReal.ofReal (∏ i ∈ Finset.range n, Real.exp (-rates i * x)) := by
          apply iInf_congr
          intro n
          exact hfinite n
    _ = ENNReal.ofReal
        (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-rates i * x)) := by
          rw [ENNReal.ofReal_iInf]
    _ = ENNReal.ofReal (Real.exp (-(∑' i, rates i) * x)) := by
          rw [countable_exponential_tail_product rates x hrates hsummable hx]

end ProSto.Poisson
