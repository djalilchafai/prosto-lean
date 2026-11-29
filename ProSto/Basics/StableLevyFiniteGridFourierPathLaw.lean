import ProSto.Basics.StableLevyFiniteGridStoppedSums
import ProSto.Basics.StableLevyFiniteGridDurationBounds
import ProSto.Basics.StableLevyFourierProductIdentity

/-! The whole discrete Fourier path on a finite grid is an actual
measurable function of its finite value vector. The equality of laws is
derived using the zero-duration tails and exact prefix identities. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyFiniteGridFourierPath {k : ℕ} (α p θ : ℝ)
    (u : Fin (k+1) → ℝ≥0) (z : Fin (k+1) → ℝ) (n : ℕ) : ℂ :=
  let j : Fin (k+1) := ⟨min n k,Nat.lt_succ_iff.mpr (Nat.min_le_right _ _)⟩
  Complex.exp (-(((u j : ℝ)-(u 0 : ℝ) : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ)*
    Complex.exp (((θ*z j : ℝ) : ℂ)*Complex.I)

theorem stableLevyFiniteGridFourierPath_measurable {k : ℕ} (α p θ : ℝ)
    (u : Fin (k+1) → ℝ≥0) : Measurable (stableLevyFiniteGridFourierPath α p θ u) := by
  apply measurable_pi_iff.mpr
  intro n
  unfold stableLevyFiniteGridFourierPath
  fun_prop

theorem stableLevyFiniteGridDuration_real_prefix_exact {k : ℕ}
    (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (n : ℕ) :
    (∑ j : Fin n, (stableLevyFiniteGridDuration u j.val : ℝ)) =
      (u ⟨min n k,Nat.lt_succ_iff.mpr (Nat.min_le_right _ _)⟩ : ℝ)-(u 0 : ℝ) := by
  rw [← Finset.sum_range (fun j => (stableLevyFiniteGridDuration u j : ℝ))]
  have hz (j : ℕ) (hj : k ≤ j) : (stableLevyFiniteGridDuration u j : ℝ) = 0 := by
    simp only [stableLevyFiniteGridDuration,dite_eq_right (not_lt.mpr hj),NNReal.coe_zero]
  rw [stableLevy_finite_grid_stopped_sum _ hz n]
  have he : (fun j : Fin k => (stableLevyFiniteGridDuration u j.val : ℝ)) =
      fun j => (u j.succ : ℝ)-(u j.castSucc : ℝ) := by
    funext j
    rw [stableLevyFiniteGridDuration_fin,NNReal.coe_sub (hu (Fin.castSucc_le_succ j))]
  rw [he,stableLevyCumulativeVector_telescope (fun j => (u j : ℝ))]

theorem stableLevy_finite_grid_fourier_path_law (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) :
    HasLaw
      (fun z : ℕ → ℝ => fun n => stableLevyIndependentProduct (fun j (z : ℕ → ℝ) => z j)
        (fun j => stableLevyFourierFactor α p θ (stableLevyFiniteGridDuration u j)) n z)
      ((stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u).map (stableLevyFiniteGridFourierPath α p θ u))
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration u)) := by
  have hvalue := stableLevy_finite_grid_value_model α p hα hα2 hp0 hp1 u
  have hφ : HasLaw (stableLevyFiniteGridFourierPath α p θ u)
      ((stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u).map (stableLevyFiniteGridFourierPath α p θ u))
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u) :=
    ⟨(stableLevyFiniteGridFourierPath_measurable α p θ u).aemeasurable,rfl⟩
  apply (hφ.fun_comp hvalue).congr
  filter_upwards [stableLevy_finite_grid_tail_zero_ae α p hα hα2 hp0 hp1 u] with z hz
  funext n
  rw [stableLevy_fourier_product_identity,stableLevyFiniteGridDuration_real_prefix_exact u hu]
  rw [← Finset.sum_range (fun j => z j),stableLevy_finite_grid_stopped_sum z hz n]
  rfl

end ProSto.Basics
