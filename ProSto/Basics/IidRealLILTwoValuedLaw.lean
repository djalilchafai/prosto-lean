import ProSto.Basics.IidRealLILTwoPointLaw

/-! Identification of the actual two-endpoint law from its derived mean.
This elementary helper is applied after optional stopping at Brownian exits.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLILTwoValuedLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : AEMeasurable X P) (hi : Integrable X P) (a b : ℝ≥0)
    (hs : ∀ᵐ ω ∂P, X ω = -(a : ℝ) ∨ X ω = b) (hc : (∫ ω, X ω ∂P) = 0) :
    HasLaw X (iidRealLILTwoPointLaw a b) P := by
  refine ⟨hm, ?_⟩
  by_cases hz : a + b = 0
  · have ha : a = 0 := (add_eq_zero.mp hz).1
    have hb : b = 0 := (add_eq_zero.mp hz).2
    have he : X =ᵐ[P] fun _ => (0 : ℝ) := by
      filter_upwards [hs] with ω hω
      simpa [ha, hb] using hω
    rw [Measure.map_congr he]
    simp [iidRealLILTwoPointLaw, ha, hb]
  · have hab : -(a : ℝ) ≠ (b : ℝ) := by
      intro he
      have he' : (a : ℝ) + b = 0 := by linarith
      exact hz (by exact_mod_cast he')
    have hmap := (Measure.ae_eq_or_eq_iff_map_eq_dirac_add_dirac hm hab).mp hs
    let u := P (X ⁻¹' {-(a : ℝ)})
    let v := P (X ⁻¹' {(b : ℝ)})
    have hu : u ≠ ∞ := measure_ne_top _ _
    have hv : v ≠ ∞ := measure_ne_top _ _
    have huv : u + v = 1 := by
      have hh := congrArg (fun μ : Measure ℝ => μ univ) hmap
      simpa [u, v, Measure.map_apply_of_aemeasurable hm MeasurableSet.univ] using hh.symm
    have hsreal : u.toReal + v.toReal = 1 := by
      rw [← ENNReal.toReal_add hu hv, huv, ENNReal.toReal_one]
    have hmean : -(a : ℝ) * u.toReal + (b : ℝ) * v.toReal = 0 := by
      have hh := (integral_map (f := id) hm (by fun_prop)).symm
      rw [hmap, integral_add_measure
        ((integrable_dirac (f := id) (by simp)).smul_measure hu)
        ((integrable_dirac (f := id) (by simp)).smul_measure hv)] at hh
      simpa only [integral_smul_measure, integral_dirac, id_eq, smul_eq_mul, hc,
        mul_comm] using hh.symm
    have hden : (a : ℝ) + b ≠ 0 := by exact_mod_cast hz
    have heU : u.toReal = (b : ℝ) / ((a : ℝ) + b) := by
      apply (eq_div_iff hden).mpr
      nlinarith
    have heV : v.toReal = (a : ℝ) / ((a : ℝ) + b) := by
      apply (eq_div_iff hden).mpr
      nlinarith
    have hU : u = ((b / (a + b) : ℝ≥0) : ℝ≥0∞) := by
      apply (ENNReal.toReal_eq_toReal_iff' hu ENNReal.coe_ne_top).mp
      simpa only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_add] using heU
    have hV : v = ((a / (a + b) : ℝ≥0) : ℝ≥0∞) := by
      apply (ENNReal.toReal_eq_toReal_iff' hv ENNReal.coe_ne_top).mp
      simpa only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_add] using heV
    simpa only [iidRealLILTwoPointLaw, ite_eq_right hz] using
      (hmap.trans (by rw [show P (X ⁻¹' {-(a : ℝ)}) = u from rfl,
        show P (X ⁻¹' {(b : ℝ)}) = v from rfl, hU, hV]))

end ProSto.Basics
