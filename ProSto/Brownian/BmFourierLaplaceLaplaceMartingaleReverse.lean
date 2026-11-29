import ProSto.Brownian.BmFourierLaplaceExponentialProcesses

/-! Cancel the adapted Laplace factor. The all-frequency martingale
hypothesis supplies the square moments needed for the unbounded pull-out. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_laplace_martingale_conditional
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : ∀ t, Measurable[F t] (B t))
    (hN : ∀ freq : Fin d → ℝ, Martingale (sourceBrownianLaplaceExponential B freq) F P)
    (freq : Fin d → ℝ) (s t : ℝ≥0) (hst : s ≤ t) :
    Integrable (fun ω => Real.exp (sourceBrownianDot freq (B t ω-B s ω))) P ∧
    P[(fun ω => Real.exp (sourceBrownianDot freq (B t ω-B s ω))) | F s] =ᵐ[P]
      fun _ => Real.exp (((t : ℝ)-(s : ℝ))*sourceBrownianFrequencySquare freq/2) := by
  let a : ℝ := sourceBrownianFrequencySquare freq/2
  let G := fun ω => Real.exp (-sourceBrownianDot freq (B s ω)+a*(t : ℝ))
  let X := fun ω => Real.exp (sourceBrownianDot freq (B t ω-B s ω))
  have hm (r : ℝ≥0) : Measurable (B r) := (hB r).mono (F.le r) le_rfl
  have hprod := (sourceBrownian_laplace_martingale_exp_memLp_two P F B hm hN freq t).integrable_mul
    (sourceBrownian_laplace_martingale_exp_memLp_two P F B hm hN (fun i => (-1)*freq i) s)
  have hX : Integrable X P := by
    apply hprod.congr
    filter_upwards with ω
    dsimp [X]
    rw [← Real.exp_add, sourceBrownianDot_sub, sourceBrownianDot_scale]
    congr 1
    ring
  refine ⟨hX, ?_⟩
  have hLin : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
  have hXs : Measurable[F s] (fun ω => sourceBrownianDot freq (B s ω)) := hLin.comp (hB s)
  have hG : StronglyMeasurable[F s] G := by
    apply Measurable.stronglyMeasurable
    dsimp [G]
    fun_prop
  have he : (fun ω => G ω*sourceBrownianLaplaceExponential B freq t ω)=X := by
    funext ω
    dsimp [G, X, sourceBrownianLaplaceExponential]
    rw [← Real.exp_add, sourceBrownianDot_sub]
    congr 1
    dsimp [a]
    ring
  have hp : Integrable (fun ω => G ω*sourceBrownianLaplaceExponential B freq t ω) P :=
    hX.congr (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
  have hPull := condExp_mul_of_stronglyMeasurable_left hG hp ((hN freq).integrable t)
  change P[(fun ω => G ω*sourceBrownianLaplaceExponential B freq t ω) | F s] =ᵐ[P]
    (fun ω => G ω*P[sourceBrownianLaplaceExponential B freq t | F s] ω) at hPull
  have hCong : P[X | F s] =ᵐ[P] P[(fun ω => G ω*sourceBrownianLaplaceExponential B freq t ω) | F s] :=
    condExp_congr_ae (Filter.Eventually.of_forall fun ω => (congrFun he ω).symm)
  filter_upwards [hCong, hPull, (hN freq).2 s t hst] with ω hc hp hn
  change P[X | F s] ω = _
  rw [hc, hp, hn]
  dsimp [G, sourceBrownianLaplaceExponential]
  rw [← Real.exp_add]
  congr 1
  dsimp [a]
  ring

end ProSto.Brownian
