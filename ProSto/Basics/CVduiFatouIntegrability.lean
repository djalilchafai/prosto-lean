import Mathlib

/-!
# Fatou substep in the converse of the improved dominated convergence theorem

Source: `ch-rappels.tex`, proof of `cvdui`, converse for `p = 1`, around
lines 935–943. The course first extracts an almost-surely convergent
subsequence, then applies Fatou to the absolute values and uses the uniform
`L¹` bound. This file formalizes that Fatou step, with the almost-sure
convergence of the selected subsequence stated explicitly.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fatou's lemma transfers a uniform bound on the absolute integrals of an
almost-surely convergent sequence to integrability of its limit. This is the
Fatou step in the course's proof of `cvdui`; subsequence extraction from
convergence in probability is a separate source step. -/
theorem integrable_limit_of_ae_tendsto_of_lintegral_abs_bounded
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hX : Measurable X)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (X ω)))
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal |f n ω| ∂μ ≤ C) :
    Integrable X μ := by
  have hnormMeas (n : ℕ) :
      Measurable (fun ω => ENNReal.ofReal |f n ω|) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      (measurable_abs.comp (hf n))
  have hnormTendsto : ∀ᵐ ω ∂μ,
      Tendsto (fun n => ENNReal.ofReal |f n ω|) atTop
        (𝓝 (ENNReal.ofReal |X ω|)) := by
    filter_upwards [hlim] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto (|X ω|)).comp
      ((continuous_abs.tendsto (X ω)).comp hω)
  have hfatou := lintegral_liminf_le'
    (μ := μ) (f := fun n ω => ENNReal.ofReal |f n ω|)
    (u := atTop) (fun n => (hnormMeas n).aemeasurable)
  have hliminf_eq : ∀ᵐ ω ∂μ,
      Filter.liminf (fun n => ENNReal.ofReal |f n ω|) atTop =
        ENNReal.ofReal |X ω| := by
    filter_upwards [hnormTendsto] with ω hω
    exact hω.liminf_eq
  have hfatouX :
      (∫⁻ ω, ENNReal.ofReal |X ω| ∂μ) ≤
        Filter.liminf (fun n => ∫⁻ ω, ENNReal.ofReal |f n ω| ∂μ) atTop := by
    calc
      (∫⁻ ω, ENNReal.ofReal |X ω| ∂μ) =
          ∫⁻ ω, Filter.liminf
            (fun n => ENNReal.ofReal |f n ω|) atTop ∂μ := by
              apply lintegral_congr_ae
              filter_upwards [hliminf_eq] with ω hω
              exact hω.symm
      _ ≤ Filter.liminf
          (fun n => ∫⁻ ω, ENNReal.ofReal |f n ω| ∂μ) atTop := hfatou
  have hlimsupBound :
      Filter.limsup (fun n => ∫⁻ ω, ENNReal.ofReal |f n ω| ∂μ) atTop ≤ C :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall hbound)
  have hliminfBound :
      Filter.liminf (fun n => ∫⁻ ω, ENNReal.ofReal |f n ω| ∂μ) atTop ≤ C :=
    (Filter.liminf_le_limsup (f := atTop)).trans hlimsupBound
  refine ⟨hX.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using hfatouX.trans_lt (hliminfBound.trans_lt hC)

end ProSto.Basics
