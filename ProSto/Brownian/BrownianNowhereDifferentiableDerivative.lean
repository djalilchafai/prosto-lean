import ProSto.Brownian.BrownianNowhereDifferentiableAllTimes
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The source time domain is R+. At zero, differentiability means a finite
right derivative, expressed intrinsically by differentiability within Ici 0.
At positive times this includes ordinary two-sided differentiability. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianNowhereRealExtension (f : ℝ≥0 → ℝ) (t : ℝ) : ℝ := f (Real.toNNReal t)

lemma brownianNowhere_differentiable_implies_right_lipschitz
    (f : ℝ≥0 → ℝ) (s : ℝ≥0)
    (hd : DifferentiableWithinAt ℝ (brownianNowhereRealExtension f) (Ici 0) (s : ℝ)) :
    BrownianNowhereRightLipschitzAt f s := by
  obtain ⟨c,hc,he⟩ := Asymptotics.isBigO_iff'.mp hd.isBigO_sub
  obtain ⟨δ,hδ,hδbound⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨C,hC⟩ := exists_nat_gt c
  refine ⟨C,δ,hδ,?_⟩
  intro t hst htd
  have hstR : (s : ℝ)≤(t : ℝ) := by exact_mod_cast hst
  have hx : (t : ℝ)∈Metric.ball (s : ℝ) δ ∩ Ici 0 := by
    exact ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hstR)] using htd,
      t.coe_nonneg⟩
  have hh := hδbound hx
  change ‖brownianNowhereRealExtension f (t : ℝ)-brownianNowhereRealExtension f (s : ℝ)‖ ≤ c*‖(t : ℝ)-(s : ℝ)‖ at hh
  simp only [brownianNowhereRealExtension,Real.toNNReal_coe,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hstR)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hC.le (sub_nonneg.mpr hstR))

 theorem brownian_nowhere_differentiable_simultaneously
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      ¬DifferentiableWithinAt ℝ (brownianNowhereRealExtension (fun t => B t ω)) (Ici 0) (s : ℝ) := by
  filter_upwards [brownianNowhere_no_right_lipschitz_all_times P B hi hl] with ω hω
  intro s hs
  exact hω s (brownianNowhere_differentiable_implies_right_lipschitz _ s hs)

end ProSto.Brownian
