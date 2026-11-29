import ProSto.Martingales.ContinuousLocalDyadicDifferenceEnergy

/-! The actual dyadic terminal left sums are Cauchy in second-moment energy.
Small coefficients and rare-event energy are both derived from primitive
bounded-martingale and AE continuity data, not supplied as limit contracts. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_physicalLeft_energy_cauchy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (∫ ω, (continuousLocal_physicalTerminalLeftSum M T (n+m) ω-
        continuousLocal_physicalTerminalLeftSum M T n ω)^2 ∂P) < η := by
  let ε : ℝ := min 1 (η/(8*(K^2+1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεbound : ε*(8*(K^2+1)) ≤ η :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 8*(K^2+1))).1 (min_le_right _ _)
  have hsquare : ε^2 ≤ ε := by nlinarith
  have hsmall : ε^2*K^2+4*K^2*ε < η := by
    have hh := mul_le_mul_of_nonneg_right hsquare (sq_nonneg K)
    have hp : 0 ≤ ε*K^2 := mul_nonneg hε.le (sq_nonneg K)
    nlinarith
  filter_upwards [continuousLocal_dyadic_bad_quadratic_energy_small hM K hK hbM hc T ε ε hε hε]
    with n hn
  intro m
  have hd := continuousLocal_dyadic_left_difference_energy hM K hK hbM T ε hε.le n m
  have hr := mul_le_mul_of_nonneg_left (hn m) (by positivity : (0 : ℝ) ≤ 4*K^2)
  linarith

end
end ProSto.Martingales
