import ProSto.Gaussian.GaussianExerciseWickActualLaw

/-! The literal pairing sum transported from the actual N(0,K) measure to
arbitrary source random vectors. No measurability strengthening is added to
HasLaw, and every finite-product integral is proved integrable. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem gaussianExerciseWick_products_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 K) μ) (m : ℕ)
    (f : Fin m → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    Integrable (fun ω => ∏ i, f i (X ω)) μ := by
  have hh := (wick_full_source_theorem (multivariateGaussian 0 K) id measurable_id
    (by simpa only [Measure.map_id] using gaussianScalarTests_of_isGaussian (multivariateGaussian 0 K)) (by simp)).1 m (fun i => (f i).toLinearMap)
  exact hX.integrable_comp hh

theorem gaussianExerciseWick_even_product
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 K) μ) (n : ℕ)
    (f : Fin (2*n) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    (∫ ω, ∏ i, f i (X ω) ∂μ) =
      ∑ A : WickPairing (2*n),
        wickPairingWeight A (fun i j => ∫ ω, f i (X ω)*f j (X ω) ∂μ) := by
  have hc := wick_source_even_linearForm_product (multivariateGaussian 0 K) id measurable_id
    (by simpa only [Measure.map_id] using gaussianScalarTests_of_isGaussian (multivariateGaussian 0 K)) (by simp) n (fun i => (f i).toLinearMap)
  have hp : (∫ ω, ∏ i, f i (X ω) ∂μ) = ∫ x, ∏ i, f i x ∂multivariateGaussian 0 K :=
    hX.integral_comp (f := fun x => ∏ i, f i x) (by fun_prop)
  rw [hp]
  calc
    _ = ∑ A : WickPairing (2*n),
        wickPairingWeight A (fun i j => ∫ x, f i x*f j x ∂multivariateGaussian 0 K) := hc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      congr 1
      funext i j
      exact (hX.integral_comp (f := fun x => f i x*f j x) (by fun_prop)).symm

theorem gaussianExerciseWick_odd_product
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 K) μ) (n : ℕ)
    (f : Fin (2*n+1) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    (∫ ω, ∏ i, f i (X ω) ∂μ) = 0 := by
  have hc := (wick_full_source_theorem (multivariateGaussian 0 K) id measurable_id
    (by simpa only [Measure.map_id] using gaussianScalarTests_of_isGaussian (multivariateGaussian 0 K)) (by simp)).2.2.1 n (fun i => (f i).toLinearMap)
  calc
    _ = ∫ x, ∏ i, f i x ∂multivariateGaussian 0 K := hX.integral_comp (f := fun x => ∏ i, f i x) (by fun_prop)
    _ = 0 := hc

end ProSto.Gaussian
