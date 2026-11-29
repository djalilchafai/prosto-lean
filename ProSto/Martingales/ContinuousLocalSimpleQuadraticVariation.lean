import ProSto.Martingales.ContinuousLocalSimpleLeftSumAlgebra

/-! Actual finite quadratic sums for arbitrary bounded true martingales.
Their first moments are derived from the continuous-time left-sum martingale
and finite quadratic algebra. No Gaussian increments or desired moment
identity are assumptions. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_simpleQuadraticSum {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, (M (min t (a (i+1))) ω-M (min t (a i)) ω)^2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_simpleQuadraticSum_integrable (hM : Martingale M F P)
    (K : ℝ) (hb : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ ≤ K)
    (a : ℕ → ℝ≥0) (N : ℕ) (t : ℝ≥0) :
    Integrable (continuousLocal_simpleQuadraticSum M a N t) P := by
  have h2 (s : ℝ≥0) : MemLp (M s) 2 P :=
    MemLp.of_bound ((hM.stronglyMeasurable s).mono (F.le s)).aestronglyMeasurable K
      (hb.mono (fun ω hω => hω s))
  exact integrable_finsetSum _ (fun i hi => ((h2 _).sub (h2 _)).integrable_sq)

/-- The finite quadratic sum has the actual variance increment as first
moment, without a supplied quadratic-variation or isometry contract. -/
theorem continuousLocal_simpleQuadraticSum_expectation (hM : Martingale M F P)
    (K : ℝ) (hb : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ ≤ K)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) (t : ℝ≥0) :
    (∫ ω, continuousLocal_simpleQuadraticSum M a N t ω ∂P)=
      (∫ ω, (M (min t (a N)) ω)^2 ∂P)-(∫ ω, (M (min t (a 0)) ω)^2 ∂P) := by
  have h2 (s : ℝ≥0) : MemLp (M s) 2 P :=
    MemLp.of_bound ((hM.stronglyMeasurable s).mono (F.le s)).aestronglyMeasurable K
      (hb.mono (fun ω hω => hω s))
  have hI := continuousLocal_simpleLeftSum_martingale hM a ha K hb N
  have hiQ := continuousLocal_simpleQuadraticSum_integrable hM K hb a N t
  have hmean := hI.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [Measure.restrict_univ,continuousLocal_simpleLeftSum_zero,integral_zero] at hmean
  have heq : (∫ ω, ((M (min t (a N)) ω)^2-(M (min t (a 0)) ω)^2) ∂P)=
      ∫ ω, (2*continuousLocal_simpleLeftSum M a N t ω+continuousLocal_simpleQuadraticSum M a N t ω) ∂P := by
    apply integral_congr_ae
    exact Eventually.of_forall (continuousLocal_simpleLeftSum_quadratic_identity M a ha N t)
  rw [integral_sub (h2 _).integrable_sq (h2 _).integrable_sq,
    integral_add ((hI.integrable t).const_mul 2) hiQ,integral_const_mul] at heq
  rw [← hmean] at heq
  linarith

/-- The first moment is bounded independently of the number and placement
of grid points. Only the actual original martingale bound is supplied. -/
theorem continuousLocal_simpleQuadraticSum_expectation_bound (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ ≤ K)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) (t : ℝ≥0) :
    (∫ ω, continuousLocal_simpleQuadraticSum M a N t ω ∂P) ≤ K^2 := by
  rw [continuousLocal_simpleQuadraticSum_expectation hM K hb a ha N t]
  have h2 (s : ℝ≥0) : MemLp (M s) 2 P :=
    MemLp.of_bound ((hM.stronglyMeasurable s).mono (F.le s)).aestronglyMeasurable K
      (hb.mono (fun ω hω => hω s))
  have hmean : (∫ ω, (M (min t (a N)) ω)^2 ∂P) ≤ K^2 := by
    calc
      _ ≤ ∫ ω, K^2 ∂P := integral_mono_ae (h2 _).integrable_sq (integrable_const _) (by
        filter_upwards [hb] with ω hω
        have hh := hω (min t (a N))
        rw [Real.norm_eq_abs] at hh
        nlinarith [sq_abs (M (min t (a N)) ω),abs_nonneg (M (min t (a N)) ω)])
      _ = _ := by simp
  have hpos : 0 ≤ ∫ ω, (M (min t (a 0)) ω)^2 ∂P := integral_nonneg (fun ω => sq_nonneg _)
  linarith

end
end ProSto.Martingales
