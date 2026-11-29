import ProSto.Martingales.MandelbrotCascadeBoundaryCountermodels
import ProSto.Martingales.MandelbrotCascadeFiltration

/-! The commented alternative at exam2025:202–203 retains only one
generation. In a genuine original iid model these sigma-algebras are not
increasing. The accepted corrected companion is the cumulative history. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

abbrev mandelbrotCascadeSingleGenerationSigma {Ω : Type*}
    (W : List Bool → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ v : List Bool, ⨆ (_ : v.length = k), MeasurableSpace.comap (W v) inferInstance

namespace MandelbrotCascadeExponentialModel

theorem single_generation_sigma_not_le :
    ¬ mandelbrotCascadeSingleGenerationSigma W 1 ≤ mandelbrotCascadeSingleGenerationSigma W 2 := by
  have hfirst : Measurable[mandelbrotCascadeSingleGenerationSigma W 1] (W [false]) :=
    Measurable.of_comap_le (le_iSup_of_le [false] (le_iSup_of_le (by simp) le_rfl))
  have hd : Disjoint ({[false]} : Set (List Bool)) {v | v.length=2} := by
    apply disjoint_left.mpr
    intro v hv hlen
    have he : v=[false] := hv
    subst v
    simp at hlen
  have hind := indep_iSup_of_disjoint (fun v => (weight_measurable v).comap_le)
    weight_independent hd
  have hi : Indep (MeasurableSpace.comap (W [false]) inferInstance)
      (mandelbrotCascadeSingleGenerationSigma W 2) P := by
    simpa [mandelbrotCascadeSingleGenerationSigma] using hind
  intro hle
  have hm : Measurable[mandelbrotCascadeSingleGenerationSigma W 2] (W [false]) :=
    hfirst.mono hle le_rfl
  have hself : IndepFun (W [false]) (W [false]) P :=
    indep_of_indep_of_le_right hi hm.comap_le
  have hh := hself.integral_mul_eq_mul_integral (weight_integrable [false]).aestronglyMeasurable (weight_integrable [false]).aestronglyMeasurable
  have hs : (∫ ω, W [false] ω * W [false] ω ∂P) = 2 := by
    simpa only [pow_two] using weight_second_moment [false]
  simp only [Pi.mul_apply] at hh
  rw [hs,weight_mean] at hh
  norm_num at hh

theorem literal_single_generation_filtration_false :
    ¬ Monotone (mandelbrotCascadeSingleGenerationSigma W) := by
  intro hm
  exact single_generation_sigma_not_le (hm (by norm_num : (1:ℕ)≤2))

end MandelbrotCascadeExponentialModel
end ProSto.Martingales
