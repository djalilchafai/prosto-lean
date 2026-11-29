import ProSto.Basics.StableLevyFiniteGridDurationBounds
import ProSto.Basics.StableLevyFourierUpcrossingBounds

/-! Cardinality-independent Fourier upcrossing bounds on every actual
finite stable-increment grid, for both real and imaginary coordinates. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_finite_grid_real_upcrossing_bound (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (N : ℕ) (a b : ℝ) :
    (b-a)*(∫ z, (upcrossingsBefore a b
      (fun n z => (stableLevyIndependentProduct (fun j (z : ℕ → ℝ) => z j)
        (fun j => stableLevyFourierFactor α p θ (stableLevyFiniteGridDuration u j)) n z).re) N z : ℝ)
      ∂stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration u)) ≤
      Real.exp ((u (Fin.last k) : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)+|a| := by
  exact stableLevy_fourier_upcrossing_bound _ _ (fun j => measurable_pi_apply j)
    (stableLevyIndependentIncrementSequenceLaw_independent α p hα hα2 hp0 hp1 _)
    α p θ hα hα2 hp0 hp1 _
    (stableLevyIndependentIncrementSequenceLaw_eval α p hα hα2 hp0 hp1 _)
    Complex.reCLM Complex.re_le_norm N (u (Fin.last k))
    (stableLevyFiniteGridDuration_real_prefix_le u hu N) a b

theorem stableLevy_finite_grid_imaginary_upcrossing_bound (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (N : ℕ) (a b : ℝ) :
    (b-a)*(∫ z, (upcrossingsBefore a b
      (fun n z => (stableLevyIndependentProduct (fun j (z : ℕ → ℝ) => z j)
        (fun j => stableLevyFourierFactor α p θ (stableLevyFiniteGridDuration u j)) n z).im) N z : ℝ)
      ∂stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration u)) ≤
      Real.exp ((u (Fin.last k) : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)+|a| := by
  exact stableLevy_fourier_upcrossing_bound _ _ (fun j => measurable_pi_apply j)
    (stableLevyIndependentIncrementSequenceLaw_independent α p hα hα2 hp0 hp1 _)
    α p θ hα hα2 hp0 hp1 _
    (stableLevyIndependentIncrementSequenceLaw_eval α p hα hα2 hp0 hp1 _)
    Complex.imCLM Complex.im_le_norm N (u (Fin.last k))
    (stableLevyFiniteGridDuration_real_prefix_le u hu N) a b

end ProSto.Basics
