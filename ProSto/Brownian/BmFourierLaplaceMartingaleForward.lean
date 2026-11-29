import ProSto.Brownian.BmFourierLaplaceSourceEvalLaw
import ProSto.Brownian.BmFourierLaplaceExponentialProcesses

/-! The forward Fourier and Laplace exponential martingale calculations.
Actual endpoint and increment integrability is discharged before pull-out. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceBrownian_fourier_exponential_integrable
    (hm : ∀ t, Measurable (B t)) (freq : Fin d → ℝ) (t : ℝ≥0) :
    Integrable (sourceBrownianFourierExponential B freq t) P := by
  have hLin : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
  have hDot := hLin.comp (hm t)
  apply Integrable.mono' (integrable_const (Real.exp (sourceBrownianFrequencySquare freq*(t : ℝ)/2)))
  · have hMeas : Measurable (sourceBrownianFourierExponential B freq t) := by
      unfold sourceBrownianFourierExponential
      fun_prop
    exact hMeas.aestronglyMeasurable
  · filter_upwards with ω
    simp [sourceBrownianFourierExponential, Complex.norm_exp]

theorem sourceBrownian_fourier_exponential_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (freq : Fin d → ℝ) :
    Martingale (sourceBrownianFourierExponential B freq) F P := by
  have hLin : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
  have hm (r : ℝ≥0) : Measurable (B r) := (hB.adapted r).mono (F.le r) le_rfl
  have hint := sourceBrownian_fourier_exponential_integrable (P := P) hm freq
  refine ⟨?_, ?_⟩
  · intro r
    have hDot := hLin.comp (hB.adapted r)
    apply Measurable.stronglyMeasurable
    unfold sourceBrownianFourierExponential
    fun_prop
  · intro s t hst
    let H := fun ω => Complex.exp ((sourceBrownianDot freq (B s ω) : ℂ)*Complex.I+
      ((sourceBrownianFrequencySquare freq*(t : ℝ)/2 : ℝ) : ℂ))
    let U := fun ω => Complex.exp ((sourceBrownianDot freq (B t ω-B s ω) : ℂ)*Complex.I)
    have hDot := hLin.comp (hB.adapted s)
    have hH : StronglyMeasurable[F s] H := by
      apply Measurable.stronglyMeasurable
      dsimp [H]
      fun_prop
    have hU : Integrable U P := by
      apply Integrable.mono' (integrable_const (1 : ℝ))
      · have hD := hLin.comp ((hm t).sub (hm s))
        have hg : Measurable U := by dsimp [U]; fun_prop
        exact hg.aestronglyMeasurable
      · filter_upwards with ω
        simp [U, Complex.norm_exp]
    have he : (fun ω => H ω*U ω)=sourceBrownianFourierExponential B freq t := by
      funext ω
      dsimp [H, U, sourceBrownianFourierExponential]
      rw [← Complex.exp_add, sourceBrownianDot_sub]
      congr 1
      push_cast
      ring
    have hp : Integrable (fun ω => H ω*U ω) P :=
      (hint t).congr (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
    have hPull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hH hp hU
    change P[(fun ω => H ω*U ω) | F s] =ᵐ[P] (fun ω => H ω*P[U | F s] ω) at hPull
    have hCong : P[sourceBrownianFourierExponential B freq t | F s] =ᵐ[P]
        P[(fun ω => H ω*U ω) | F s] :=
      condExp_congr_ae (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
    have hc := sourceBrownian_conditional_fourier hB s t hst freq
    filter_upwards [hCong, hPull, hc] with ω hcon hp hc
    rw [hcon, hp, hc]
    dsimp [H, sourceBrownianFourierExponential]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem sourceBrownian_laplace_exponential_integrable
    (hB : IsSourceFilteredBrownianFromStart d P F B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (freq : Fin d → ℝ) (t : ℝ≥0) :
    Integrable (sourceBrownianLaplaceExponential B freq t) P := by
  have h := (sourceBrownian_eval_exp_integrable hB h0 freq t).const_mul
    (Real.exp (-sourceBrownianFrequencySquare freq*(t : ℝ)/2))
  apply h.congr
  filter_upwards with ω
  unfold sourceBrownianLaplaceExponential
  rw [← Real.exp_add]
  congr 1
  ring

theorem sourceBrownian_laplace_exponential_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (freq : Fin d → ℝ) : Martingale (sourceBrownianLaplaceExponential B freq) F P := by
  have hLin : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
  have hint := sourceBrownian_laplace_exponential_integrable hB h0 freq
  refine ⟨?_, ?_⟩
  · intro r
    have hDot := hLin.comp (hB.adapted r)
    apply Measurable.stronglyMeasurable
    unfold sourceBrownianLaplaceExponential
    fun_prop
  · intro s t hst
    let H := fun ω => Real.exp (sourceBrownianDot freq (B s ω)-sourceBrownianFrequencySquare freq*(t : ℝ)/2)
    let U := fun ω => Real.exp (sourceBrownianDot freq (B t ω-B s ω))
    have hDot := hLin.comp (hB.adapted s)
    have hH : StronglyMeasurable[F s] H := by
      apply Measurable.stronglyMeasurable
      dsimp [H]
      fun_prop
    have hU : Integrable U P := sourceBrownian_increment_exp_integrable hB freq s t hst
    have he : (fun ω => H ω*U ω)=sourceBrownianLaplaceExponential B freq t := by
      funext ω
      dsimp [H, U, sourceBrownianLaplaceExponential]
      rw [← Real.exp_add, sourceBrownianDot_sub]
      congr 1
      ring
    have hp : Integrable (fun ω => H ω*U ω) P :=
      (hint t).congr (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
    have hPull := condExp_mul_of_stronglyMeasurable_left hH hp hU
    change P[(fun ω => H ω*U ω) | F s] =ᵐ[P] (fun ω => H ω*P[U | F s] ω) at hPull
    have hCong : P[sourceBrownianLaplaceExponential B freq t | F s] =ᵐ[P]
        P[(fun ω => H ω*U ω) | F s] :=
      condExp_congr_ae (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
    have hc := sourceBrownian_conditional_laplace hB s t hst freq
    filter_upwards [hCong, hPull, hc] with ω hcon hp hc
    rw [hcon, hp, hc]
    dsimp [H, sourceBrownianLaplaceExponential]
    rw [← Real.exp_add]
    congr 1
    ring

end ProSto.Brownian
