import ProSto.Basics.StableLevyBandJumpLaw
import ProSto.Basics.StableLevyCenteredCompoundGridMaximum

/-! The small-band energy comes from the actual stable Levy density.
It supplies a vanishing upper-cutoff bound for the actual grid maximum. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyBandJumpMeasure_second_le (α p ε R : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) :
    (∫ x : ℝ,x^2 ∂stableLevyBandJumpMeasure α p ε R) ≤ (α/(2-α))*R^(2-α) := by
  have hmom := stableLevy_truncated_second_moment α p R hα hα2 hp0 hp1 (hε.trans hεR)
  have he : (fun x : ℝ => x^2) =ᵐ[stableLevyBandJumpMeasure α p ε R]
      (fun x => (stableDomainTruncate R x)^2) := by
    filter_upwards [stableLevyBandJumpMeasure_support α p ε R] with x hx
    rw [stableDomainTruncate,ite_eq_left hx.2]
  rw [integral_congr_ae he]
  have hh := integral_mono_measure (Measure.restrict_le_self : stableLevyBandJumpMeasure α p ε R ≤ stableLevyJumpMeasure α p)
    (Eventually.of_forall (fun x => sq_nonneg (stableDomainTruncate R x))) hmom.1
  exact hh.trans_eq hmom.2

theorem stableLevyBandJumpLaw_energy_le (α p ε R : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) :
    stableLevyBandJumpRate α p ε R*(∫ x : ℝ,x^2 ∂stableLevyBandJumpLaw α p ε R) ≤
      (α/(2-α))*R^(2-α) := by
  rw [stableLevyBandJumpLaw_second_intensity α p ε R hα hp0 hp1 hε hεR]
  exact stableLevyBandJumpMeasure_second_le α p ε R hα hα2 hp0 hp1 hε hεR

theorem stableLevyBand_grid_maximum_second_le (α p ε R : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0) (N : ℕ) :
    (∫ ω : StableLevyCompoundPathSample,
      (ProSto.Martingales.doobFiniteMaximum (fun j ω =>
        |stableLevyCenteredCompoundPath (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R) ω (t (j+1))|) N ω)^2
      ∂stableLevyCompoundPathInput (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R)) ≤
      4*(t (N+1) : ℝ)*((α/(2-α))*R^(2-α)) := by
  have := stableLevyBandJumpLaw_probability α p ε R hα hp0 hp1 hε hεR
  have hr : 0 < stableLevyBandJumpRate α p ε R := stableLevyBandJumpMeasure_mass_positive α p ε R hα hp0 hp1 hε hεR
  have hR : 0 ≤ R := (hε.trans hεR).le
  have hb : ∀ᵐ x : ℝ ∂stableLevyBandJumpLaw α p ε R, |x| ≤ (⟨R,hR⟩ : ℝ≥0) := stableLevyBandJumpLaw_bound α p ε R
  have hh := stableLevyCenteredCompoundPath_grid_maximum_second (stableLevyBandJumpLaw α p ε R)
    (stableLevyBandJumpRate α p ε R) hr ⟨R,hR⟩ hb t ht ht0 N
  calc
    _ ≤ 4*((stableLevyBandJumpRate α p ε R)*(t (N+1) : ℝ)*(∫ x : ℝ,x^2 ∂stableLevyBandJumpLaw α p ε R)) := hh
    _ = 4*(t (N+1) : ℝ)*((stableLevyBandJumpRate α p ε R)*(∫ x : ℝ,x^2 ∂stableLevyBandJumpLaw α p ε R)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (stableLevyBandJumpLaw_energy_le α p ε R hα hα2 hp0 hp1 hε hεR) (by positivity)

end ProSto.Basics
