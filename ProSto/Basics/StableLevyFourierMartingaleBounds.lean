import ProSto.Basics.StableLevyFourierFactorMartingale

/-! Derived real/imaginary martingales and uniform finite-horizon bounds
for Fourier products. These are path-regularization prerequisites only. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_complex_martingale_real_linear {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (P : Measure Ω) (F : Filtration ι ‹MeasurableSpace Ω›)
    (M : ι → Ω → ℂ) (hM : Martingale M F P) (T : ℂ →L[ℝ] ℝ) :
    Martingale (fun n ω => T (M n ω)) F P := by
  refine ⟨fun n => T.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable n),?_⟩
  intro i j hij
  have hc := T.comp_condExp_comm (m := F i) (hM.integrable j)
  filter_upwards [hc,hM.condExp_ae_eq hij] with ω hω hω'
  exact hω.symm.trans (congrArg T hω')

theorem stableLevy_fourier_product_norm {Ω : Type*} (X : ℕ → Ω → ℝ)
    (α p θ : ℝ) (d : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    ‖stableLevyIndependentProduct X (fun j => stableLevyFourierFactor α p θ (d j)) n ω‖ =
      Real.exp (-(∑ j : Fin n, (d j.val : ℝ))*(stableLevyContinuousCharacteristicExponent α p θ).re) := by
  unfold stableLevyIndependentProduct
  rw [Complex.norm_prod]
  simp_rw [stableLevyFourierFactor_norm]
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_mul,Finset.sum_neg_distrib]

theorem stableLevy_fourier_product_horizon_bound {Ω : Type*} (X : ℕ → Ω → ℝ)
    (α p θ : ℝ) (d : ℕ → ℝ≥0) (n : ℕ) (T : ℝ≥0)
    (hn : (∑ j : Fin n, (d j.val : ℝ)) ≤ T) (ω : Ω) :
    ‖stableLevyIndependentProduct X (fun j => stableLevyFourierFactor α p θ (d j)) n ω‖ ≤
      Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|) := by
  rw [stableLevy_fourier_product_norm]
  apply Real.exp_le_exp.mpr
  have hs : 0 ≤ ∑ j : Fin n, (d j.val : ℝ) := Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _)
  calc
    _ = (∑ j : Fin n, (d j.val : ℝ))*(-(stableLevyContinuousCharacteristicExponent α p θ).re) := by ring
    _ ≤ (∑ j : Fin n, (d j.val : ℝ))*|(stableLevyContinuousCharacteristicExponent α p θ).re| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) hs
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (abs_nonneg _)

end ProSto.Basics
