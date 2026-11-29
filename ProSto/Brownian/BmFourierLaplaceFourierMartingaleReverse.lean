import ProSto.Brownian.BmFourierLaplaceExponentialProcesses

/-! Cancel the adapted phase in the original Fourier exponential martingale.
All product integrability needed by conditional pull-out is proved. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_fourier_martingale_conditional
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : ∀ t, Measurable[F t] (B t))
    (freq : Fin d → ℝ) (hM : Martingale (sourceBrownianFourierExponential B freq) F P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    P[(fun ω => Complex.exp ((sourceBrownianDot freq (B t ω-B s ω) : ℂ)*Complex.I)) | F s] =ᵐ[P]
      fun _ => Complex.exp (-((((t : ℝ)-(s : ℝ))*sourceBrownianFrequencySquare freq/2 : ℝ) : ℂ)) := by
  let a : ℝ := sourceBrownianFrequencySquare freq/2
  let G := fun ω => Complex.exp (-(sourceBrownianDot freq (B s ω) : ℂ)*Complex.I-((a*(t : ℝ) : ℝ) : ℂ))
  let X := fun ω => Complex.exp ((sourceBrownianDot freq (B t ω-B s ω) : ℂ)*Complex.I)
  have hLin : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
  have hXs : Measurable[F s] (fun ω => sourceBrownianDot freq (B s ω)) := hLin.comp (hB s)
  have hG : StronglyMeasurable[F s] G := by
    apply Measurable.stronglyMeasurable
    dsimp [G]
    fun_prop
  have hX : Integrable X P := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · have hD : Measurable (fun ω => B t ω-B s ω) :=
        ((hB t).mono (F.le t) le_rfl).sub ((hB s).mono (F.le s) le_rfl)
      have hDot := hLin.comp hD
      have hMeas : Measurable X := by dsimp [X]; fun_prop
      exact hMeas.aestronglyMeasurable
    · filter_upwards with ω
      simp [X, Complex.norm_exp]
  have he : (fun ω => G ω*sourceBrownianFourierExponential B freq t ω)=X := by
    funext ω
    dsimp [G, X, sourceBrownianFourierExponential]
    rw [← Complex.exp_add, sourceBrownianDot_sub]
    congr 1
    dsimp [a]
    push_cast
    ring
  have hp : Integrable (fun ω => G ω*sourceBrownianFourierExponential B freq t ω) P :=
    hX.congr (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
  have hPull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hG hp (hM.integrable t)
  change P[(fun ω => G ω*sourceBrownianFourierExponential B freq t ω) | F s] =ᵐ[P]
    (fun ω => G ω*P[sourceBrownianFourierExponential B freq t | F s] ω) at hPull
  have hCong : P[X | F s] =ᵐ[P] P[(fun ω => G ω*sourceBrownianFourierExponential B freq t ω) | F s] :=
    condExp_congr_ae (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
  filter_upwards [hCong, hPull, hM.2 s t hst] with ω hc hp hm
  change P[X | F s] ω = _
  rw [hc, hp, hm]
  dsimp [G, sourceBrownianFourierExponential]
  rw [← Complex.exp_add]
  congr 1
  dsimp [a]
  push_cast
  ring

end ProSto.Brownian
