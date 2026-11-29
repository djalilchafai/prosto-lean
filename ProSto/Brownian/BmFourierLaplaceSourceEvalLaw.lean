import ProSto.Brownian.BmFourierLaplaceSourceConditionalTests

/-! Zero-start Gaussian endpoint laws and the actual exponential moments
needed to construct both source exponential martingales. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceBrownian_eval_law
    (hB : IsSourceFilteredBrownianFromStart d P F B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (t : ℝ≥0) :
    HasLaw (B t) (sourceBrownianGaussian d t) P := by
  have h := hB.increment_law_le 0 t bot_le
  simp only [tsub_zero] at h
  apply h.congr
  filter_upwards [h0] with ω hω
  simp [hω]

theorem sourceBrownian_eval_exp_integrable
    (hB : IsSourceFilteredBrownianFromStart d P F B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (freq : Fin d → ℝ) (t : ℝ≥0) :
    Integrable (fun ω => Real.exp (sourceBrownianDot freq (B t ω))) P := by
  simpa only [Function.comp_def] using
    (sourceBrownian_eval_law hB h0 t).integrable_comp (sourceBrownianGaussian_dot_exp_integrable freq t)

theorem sourceBrownian_increment_exp_integrable
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (freq : Fin d → ℝ) (s t : ℝ≥0) (hst : s ≤ t) :
    Integrable (fun ω => Real.exp (sourceBrownianDot freq (B t ω-B s ω))) P := by
  simpa only [Function.comp_def] using (hB.increment_law_le s t hst).integrable_comp
    (sourceBrownianGaussian_dot_exp_integrable freq (t-s))

end ProSto.Brownian
