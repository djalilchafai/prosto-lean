import ProSto.Basics.IidRealLILSignedParts

/-! Actual size-biased magnitude measures for randomized interval embedding.
The normalization below uses the genuine first moment; its probability and
first-moment identities are derived, not supplied as target-law contracts.
This is only a construction stage of the finite-variance iid LIL.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILSizeBias (ρ : Measure ℝ≥0) (m : ℝ≥0) : Measure ℝ≥0 :=
  ρ.withDensity (fun a => ((a / m : ℝ≥0) : ℝ≥0∞))

theorem iidRealLILSizeBias_probability (ρ : Measure ℝ≥0) (m : ℝ≥0)
    (hm : 0 < m) (hi : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ)
    (he : (∫ a : ℝ≥0, (a : ℝ) ∂ρ) = (m : ℝ)) :
    IsProbabilityMeasure (iidRealLILSizeBias ρ m) := by
  constructor
  rw [iidRealLILSizeBias, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hi' : Integrable (fun a : ℝ≥0 => (a : ℝ) / m) ρ := hi.div_const _
  have he' : (∫ a : ℝ≥0, (a : ℝ) / m ∂ρ) = 1 := by
    rw [integral_div, he, div_self (by exact_mod_cast hm.ne')]
  have hh := ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall (fun a : ℝ≥0 => div_nonneg a.property m.property))
  rw [he'] at hh
  simpa only [ENNReal.ofReal_one, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal] using hh.symm

theorem iidRealLILSizeBias_integral (ρ : Measure ℝ≥0) (m : ℝ≥0)
    (f : ℝ≥0 → ℝ) :
    (∫ a, f a ∂iidRealLILSizeBias ρ m) = ∫ a, ((a : ℝ) / m) * f a ∂ρ := by
  rw [iidRealLILSizeBias, integral_withDensity_eq_integral_smul (by fun_prop)]
  simp only [NNReal.smul_def, NNReal.coe_div, smul_eq_mul]

theorem iidRealLILSizeBias_integrable (ρ : Measure ℝ≥0) (m : ℝ≥0)
    (f : ℝ≥0 → ℝ) :
    Integrable f (iidRealLILSizeBias ρ m) ↔
      Integrable (fun a : ℝ≥0 => ((a : ℝ) / m) * f a) ρ := by
  rw [iidRealLILSizeBias, integrable_withDensity_iff_integrable_smul (by fun_prop)]
  simp only [NNReal.smul_def, NNReal.coe_div, smul_eq_mul]

theorem iidRealLILSizeBias_mean (ρ : Measure ℝ≥0) (m : ℝ≥0) :
    (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILSizeBias ρ m) =
      (∫ a : ℝ≥0, (a : ℝ)^2 ∂ρ) / m := by
  rw [iidRealLILSizeBias_integral, ← integral_div]
  congr 1
  funext a
  ring

theorem iidRealLILSizeBias_integrable_id (ρ : Measure ℝ≥0) (m : ℝ≥0)
    (h : MemLp (fun a : ℝ≥0 => (a : ℝ)) 2 ρ) :
    Integrable (fun a : ℝ≥0 => (a : ℝ)) (iidRealLILSizeBias ρ m) := by
  rw [iidRealLILSizeBias_integrable]
  convert h.integrable_sq.div_const (m : ℝ) using 1
  ext a
  ring

end ProSto.Basics
