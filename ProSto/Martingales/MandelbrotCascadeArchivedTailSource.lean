import ProSto.Martingales.MandelbrotCascadeLimitAtomlessLaw
import Mathlib.MeasureTheory.Integral.Indicator

/-! The archived exam2025:523–528 assertion at every positive threshold.
The missing continuity-point hypothesis is derived as actual atomlessness of
the original cascade limit from the original nonconstant positive iid model. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales

theorem cascadeTail_tendsto_of_ae_convergence_at_nonatom
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (M : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (hm : ∀ k, Measurable (M k)) (hL : Measurable L)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k => M k ω) atTop (𝓝 (L ω)))
    (ε : ℝ) (hε : P {ω | L ω=ε}=0) :
    Tendsto (fun k => P {ω | ε<M k ω}) atTop (𝓝 (P {ω | ε<L ω})) := by
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (measurableSet_lt measurable_const hL) (fun k => measurableSet_lt measurable_const (hm k))
  have hne : ∀ᵐ ω ∂P, L ω≠ε := by
    rw [ae_iff]
    simpa only [not_not] using hε
  filter_upwards [hconv,hne] with ω ht hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · filter_upwards [ht.eventually (gt_mem_nhds hlt)] with k hk
    exact iff_of_false (not_lt_of_ge hk.le) (not_lt_of_ge hlt.le)
  · filter_upwards [ht.eventually (lt_mem_nhds hgt)] with k hk
    exact iff_of_true hk hgt

theorem mandelbrotCascade_archived_tail_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2)
    (hpositive : ∀ᵐ ω ∂P, 0<W [false] ω)
    (hnc : ¬ (W [false] =ᵐ[P] fun _ => 1)) (root : ℝ) (hroot : 0<root) :
    (∀ x : ℝ, P {ω | mandelbrotCascadeLimit W root ω=x}=0) ∧
    (∀ ε : ℝ, 0<ε →
      Tendsto (fun k => P {ω | ε < mandelbrotCascadeTotalEnergy W root k ω}) atTop
        (𝓝 (P {ω | ε < mandelbrotCascadeLimit W root ω}))) := by
  have hzero := mandelbrotCascadeLimit_no_atoms P W hm hi heq hmean hsecond hpositive hnc root hroot
  refine ⟨hzero,fun ε _ => ?_⟩
  exact cascadeTail_tendsto_of_ae_convergence_at_nonatom P _ _
    (fun k => (mandelbrotCascadeTotalEnergy_adapted W hm root k).mono
      ((mandelbrotCascadeFiltration W hm).le k) le_rfl)
    (mandelbrotCascadeLimit_measurable W hm root)
    (mandelbrotCascadeLimit_L2_properties P W hm hi heq hmean hsecond root).2.1 ε (hzero ε)

end ProSto.Martingales
