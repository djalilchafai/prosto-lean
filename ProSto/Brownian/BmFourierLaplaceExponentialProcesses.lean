import ProSto.Brownian.BmFourierLaplaceSourceConditionalTests

/-! The literal two exponential processes of bmfourierlaplace, with the
integrability consequences of the Laplace martingale hypothesis derived. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceBrownianFourierExponential {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (freq : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp ((sourceBrownianDot freq (B t ω) : ℂ)*Complex.I+
    ((sourceBrownianFrequencySquare freq*(t : ℝ)/2 : ℝ) : ℂ))

def sourceBrownianLaplaceExponential {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (freq : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (sourceBrownianDot freq (B t ω)-sourceBrownianFrequencySquare freq*(t : ℝ)/2)

theorem sourceBrownianDot_sub {d : ℕ} (freq x y : Fin d → ℝ) :
    sourceBrownianDot freq (x-y)=sourceBrownianDot freq x-sourceBrownianDot freq y := by
  simp only [sourceBrownianDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem sourceBrownian_laplace_martingale_exp_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) (freq : Fin d → ℝ)
    (hN : Martingale (sourceBrownianLaplaceExponential B freq) F P) (t : ℝ≥0) :
    Integrable (fun ω => Real.exp (sourceBrownianDot freq (B t ω))) P := by
  have h := (hN.integrable t).const_mul (Real.exp (sourceBrownianFrequencySquare freq*(t : ℝ)/2))
  apply h.congr
  filter_upwards with ω
  unfold sourceBrownianLaplaceExponential
  rw [← Real.exp_add]
  congr 1
  ring

theorem sourceBrownian_laplace_martingale_exp_memLp_two
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : ∀ t, Measurable (B t))
    (hN : ∀ freq : Fin d → ℝ, Martingale (sourceBrownianLaplaceExponential B freq) F P)
    (freq : Fin d → ℝ) (t : ℝ≥0) :
    MemLp (fun ω => Real.exp (sourceBrownianDot freq (B t ω))) 2 P := by
  have hg : Measurable (fun x : Fin d → ℝ => Real.exp (sourceBrownianDot freq x)) := by
    unfold sourceBrownianDot
    fun_prop
  apply (memLp_two_iff_integrable_sq (hg.comp (hB t)).aestronglyMeasurable).mpr
  have h := sourceBrownian_laplace_martingale_exp_integrable P F B (fun i => 2*freq i)
    (hN _) t
  simp only [sourceBrownianDot_scale] at h
  apply h.congr
  filter_upwards with ω
  simp only [Function.comp_def]
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

end ProSto.Brownian
