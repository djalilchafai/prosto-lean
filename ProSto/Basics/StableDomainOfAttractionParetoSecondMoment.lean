import ProSto.Basics.StableDomainOfAttractionParetoTails
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space

/-! Infinite second moment of the genuine primitive Pareto models,
including the critical shape-two Gaussian-domain candidate. No limit law
for that boundary candidate is claimed by this prerequisite. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_pareto_not_memLp_two (α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2) :
    ¬ MemLp (id : ℝ → ℝ) 2 (paretoMeasure 1 α) := by
  intro hL2
  have hi := hL2.integrable_sq
  change Integrable (fun x : ℝ => x^2) (volume.withDensity (paretoPDF 1 α)) at hi
  have hf : Measurable (paretoPDF 1 α) :=
    ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 α)
  have hfinite : ∀ᵐ x ∂volume, paretoPDF 1 α x < ⊤ :=
    Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hw := (integrable_withDensity_iff hf hfinite).mp hi
  have hr := hw.integrableOn (s := Ioi (1 : ℝ))
  have he : (fun x : ℝ => x^2*(paretoPDF 1 α x).toReal) =ᵐ[volume.restrict (Ioi 1)]
      (fun x : ℝ => α*x^(1-α)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1 < x at hx
    rw [paretoPDF,ENNReal.toReal_ofReal (paretoPDFReal_nonneg (by norm_num) hα.le x),
      paretoPDFReal,ite_eq_left hx.le,one_rpow,mul_one]
    rw [show x^2*(α*x^(-(α+1))) = α*(x^2*x^(-(α+1))) by ring]
    rw [← rpow_natCast x 2,← rpow_add (by linarith : 0 < x)]
    congr 1
    ring
  have hpoly : IntegrableOn (fun x : ℝ => α*x^(1-α)) (Ioi 1) volume := hr.congr he
  have hp := hpoly.const_mul α⁻¹
  have hp' : IntegrableOn (fun x : ℝ => x^(1-α)) (Ioi 1) volume := by
    change Integrable (fun x : ℝ => x^(1-α)) (volume.restrict (Ioi 1))
    simpa only [← mul_assoc,inv_mul_cancel₀ hα.ne',one_mul] using hp
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (show -1 ≤ 1-α by linarith) hp'

end ProSto.Basics
