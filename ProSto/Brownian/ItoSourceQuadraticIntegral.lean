import ProSto.Brownian.ItoSourceQuadraticSums

/-! Compatibility of the constructed finite-energy Itô integral with the
 source quadratic left-sum example. All data are on the original space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

lemma itoSourceQuadratic_output_memLp (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    MemLp (sourceQuadraticIto B T) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞)=(2 : ℝ≥0∞)*2 by norm_num,ENNReal.mul_inv,
      ← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]
    <;> norm_num⟩
  have hv := hB.isEnglishSourceBrownian.zeroStart_hasLaw hB.zero_ae T
  have hl := ((measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 T) (0 : Fin 1)).hasLaw).comp hv
  have h4 : MemLp (fun ω => B T ω 0) 4 P := hl.hasGaussianLaw.memLp (by norm_num)
  convert ((h4.mul h4).sub (memLp_const (T : ℝ))).const_mul (1/2 : ℝ) using 1
  funext ω
  simp only [sourceQuadraticIto,Pi.mul_apply,Pi.sub_apply]
  ring
  assumption

/-- The completed original-space L2 class at the actual random integrand B
 equals the independently constructed quadratic left-sum L2 class. -/
theorem sourceItoIntegralLp_quadratic (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    sourceItoIntegralLp (itoSourceQuadraticFromStart hB) 0 (fun t ω => B t ω 0)
      (itoSourceQuadratic_adapted hB) (itoSourceQuadratic_cadlag hB) T
      (itoSourceQuadratic_finite_energy hB T) =
        (itoSourceQuadratic_output_memLp hB T).toLp (sourceQuadraticIto B T) := by
  symm
  apply sourceItoIntegralLp_unique (itoSourceQuadraticFromStart hB) 0 (fun t ω => B t ω 0)
    (itoSourceQuadratic_adapted hB) (itoSourceQuadratic_cadlag hB) T
    (itoSourceQuadratic_finite_energy hB T) (itoSourceQuadraticDyadic hB T)
    ((itoSourceQuadratic_product_memLp hB T).toLp (fun p : ℝ × Ω => B (Real.toNNReal p.1) p.2 0))
  · exact (itoSourceQuadratic_product_memLp hB T).coeFn_toLp
  · apply tendsto_iff_edist_tendsto_0.mpr
    have he (n : ℕ) : edist (itoSourceQuadraticDyadic hB T n).timeLp
        ((itoSourceQuadratic_product_memLp hB T).toLp (fun p : ℝ × Ω => B (Real.toNNReal p.1) p.2 0)) =
        eLpNorm (fun p : ℝ × Ω => (itoSourceQuadraticDyadic hB T n).integrand p-
          B (Real.toNNReal p.1) p.2 0) 2 (itoSourceTimeProbability P T) := by
      rw [ItoSourceDyadicElement.timeLp,Lp.edist_toLp_toLp]
      congr 1
    simpa only [he] using itoSourceQuadratic_elementary_L2 hB T
  · apply tendsto_iff_edist_tendsto_0.mpr
    have he (n : ℕ) : edist ((itoSourceQuadraticDyadic hB T n).integralLp (itoSourceQuadraticFromStart hB) 0)
        ((itoSourceQuadratic_output_memLp hB T).toLp (sourceQuadraticIto B T)) =
        eLpNorm (fun ω => (itoSourceQuadraticDyadic hB T n).sum (B := B) 0 ω-
          sourceQuadraticIto B T ω) 2 P := by
      rw [ItoSourceDyadicElement.integralLp,Lp.edist_toLp_toLp]
      congr 1
    simpa only [he] using itoSourceQuadratic_sum_L2 hB T

theorem sourceItoIntegralLp_quadratic_ae (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    (sourceItoIntegralLp (itoSourceQuadraticFromStart hB) 0 (fun t ω => B t ω 0)
      (itoSourceQuadratic_adapted hB) (itoSourceQuadratic_cadlag hB) T
      (itoSourceQuadratic_finite_energy hB T) : Ω → ℝ) =ᵐ[P] sourceQuadraticIto B T := by
  rw [sourceItoIntegralLp_quadratic hB T]
  exact (itoSourceQuadratic_output_memLp hB T).coeFn_toLp

end
end ProSto.Brownian
