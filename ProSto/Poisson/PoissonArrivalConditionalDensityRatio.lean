import ProSto.Poisson.PoissonArrivalSplitCoordinates
import ProSto.Poisson.PoissonArrivalGammaDensity

/-! The literal density ratio in source `stato` (iii), with the STU factor
already identified as the actual sorted iid-uniform density. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poisson_arrival_conditional_density_ratio (rate : ℝ) (hr : 0 < rate)
    (n : ℕ) (t : ℝ) (w : Fin n → ℝ) :
    ENNReal.ofReal (if 0 < t then poissonArrivalGammaDensity rate n t else 0) *
        poissonUniformOrderDensity n t w =
      poissonArrivalOrderedDensity rate n (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t) := by
  classical
  have hc := poisson_arrival_snoc_cone n t w
  by_cases ht : 0 < t
  · by_cases hw : w ∈ poissonUniformSimplex n t
    · have hcone := hc.mpr ⟨ht, hw⟩
      rw [ite_eq_left ht, poissonUniformOrderDensity, Set.indicator_of_mem hw,
        poissonArrivalOrderedDensity, ite_eq_left hcone, Fin.snoc_last]
      have hcoef : (n.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ n =
          ENNReal.ofReal ((n.factorial : ℝ) / t^n) := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos ht n), ENNReal.ofReal_pow ht.le]
        simp [div_eq_mul_inv, ENNReal.inv_pow]
      rw [hcoef, ← ENNReal.ofReal_mul (by
        unfold poissonArrivalGammaDensity
        positivity)]
      congr 1
      unfold poissonArrivalGammaDensity
      have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
    · have hn : ¬ (0 < Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t 0 ∧
          StrictMono (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t)) :=
        fun h => hw (hc.mp h).2
      simp only [poissonUniformOrderDensity, Set.indicator_of_notMem hw, mul_zero,
        poissonArrivalOrderedDensity, ite_eq_right hn]
  · have hn : ¬ (0 < Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t 0 ∧
        StrictMono (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t)) := fun h => ht (hc.mp h).1
    simp only [ite_eq_right ht, ENNReal.ofReal_zero, zero_mul,
      poissonArrivalOrderedDensity, ite_eq_right hn]

end ProSto.Poisson
