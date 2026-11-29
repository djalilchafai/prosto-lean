import ProSto.Brownian.ItoSourceFiniteEnergyIntegral
import ProSto.Brownian.QuadraticStochasticSumSourceTheorem

/-! The actual Brownian integrand lies in the finite-energy input class of
 the completed integral, on every finite horizon, including zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

omit [IsProbabilityMeasure P] in
theorem itoSourceQuadraticFromStart (hB : IsSourceFilteredBrownian 1 P F B) :
    IsSourceFilteredBrownianFromStart 1 P F B :=
  ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩

omit [IsProbabilityMeasure P] in
lemma itoSourceQuadratic_adapted (hB : IsSourceFilteredBrownian 1 P F B) :
    Adapted F (fun t ω => B t ω 0) :=
  fun t => (measurable_pi_apply 0).comp (hB.adapted t)

omit [IsProbabilityMeasure P] in
lemma itoSourceQuadratic_cadlag (hB : IsSourceFilteredBrownian 1 P F B) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => B t ω 0) := by
  filter_upwards [hB.continuous_ae] with ω hω
  exact ((continuous_apply 0).comp hω).isCadlag

lemma itoSourceQuadratic_memLp (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    MemLp (fun ω => B t ω 0) 2 P := by
  have hv := hB.isEnglishSourceBrownian.zeroStart_hasLaw hB.zero_ae t
  exact (((measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 t) (0 : Fin 1)).hasLaw).comp hv).hasGaussianLaw.memLp_two

lemma itoSourceQuadratic_lintegral_square (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal ((B t ω 0)^2) ∂P) = ENNReal.ofReal (t : ℝ) := by
  have hi : Integrable (fun ω => (B t ω 0)^2) P := by
    convert (itoSourceQuadratic_memLp hB t).integrable_mul (itoSourceQuadratic_memLp hB t) using 1
    funext ω
    simp [sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun ω => sq_nonneg _)),
    sourceQuadratic_square_moment hB t]

lemma itoSourceQuadratic_finite_energy (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    itoSourceExpectedEnergy P (fun t ω => B t ω 0) T < ∞ := by
  unfold itoSourceExpectedEnergy
  simp_rw [itoSourceQuadratic_lintegral_square hB]
  have hbound : (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal (Real.toNNReal r : ℝ)) ≤
      ∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal (T : ℝ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply ENNReal.ofReal_le_ofReal
    rw [Real.coe_toNNReal r hr.1.le]
    exact hr.2
  exact lt_of_le_of_lt hbound (by simp [lintegral_const,Real.volume_Ioc, ENNReal.mul_lt_top])

lemma itoSourceQuadratic_product_memLp (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    MemLp (fun p : ℝ × Ω => B (Real.toNNReal p.1) p.2 0) 2
      (itoSourceTimeProbability P T) :=
  (itoSourceExpectedEnergy_iff_memLp P (fun t ω => B t ω 0)
    (fun t => (itoSourceQuadratic_adapted hB t).mono (F.le t) le_rfl)
    (itoSourceQuadratic_cadlag hB) T).mp (itoSourceQuadratic_finite_energy hB T)

end
end ProSto.Brownian
