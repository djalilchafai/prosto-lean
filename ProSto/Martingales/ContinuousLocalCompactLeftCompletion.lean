import ProSto.Martingales.ContinuousLocalCompactLeftDifferenceBound

/-! Actual compact-path L2 completion, derived from terminal completion and
continuous Doob. No uniform-path Cauchy/limit contract, Gaussian reduction or
complete original filtration is an input. This does not yet construct the
adapted bracket process or identify all physical-mesh quadratic variation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

 theorem continuousLocal_compactLeftLp_cauchy (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    CauchySeq (continuousLocal_compactLeftLp hM K hK hbM hc T) := by
  have hs := continuousLocal_physicalTerminalLeftLp_cauchy hM K hK hbM hc T
  rw [Metric.cauchySeq_iff] at hs ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hs (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have hmn := hN m hm n hn
  rw [dist_eq_norm] at hmn ⊢
  exact (continuousLocal_compactLeftLp_difference_bound hM K hK hbM hc T m n).trans_lt (by linarith)

 theorem continuousLocal_compactLeftLp_exists_limit (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    ∃ Z : Lp C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) 2 P,
      Tendsto (continuousLocal_compactLeftLp hM K hK hbM hc T) atTop (𝓝 Z) :=
  cauchySeq_tendsto_of_complete (continuousLocal_compactLeftLp_cauchy hM K hK hbM hc T)

/-- Explicit original-space compact-path L2 convergence of the ambient
continuous lifts of the actual finite left processes. Their simultaneous AE
identity with those actual processes is proved in the lift module. -/
theorem continuousLocal_compactLeft_actual_L2_limit (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    ∃ Z : Lp C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) 2 P,
      Tendsto (fun n => eLpNorm (continuousLocal_compactLeftLift P M hc T n-
        (Z : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ))) 2 P) atTop (𝓝 0) := by
  obtain ⟨Z,hZ⟩ := continuousLocal_compactLeftLp_exists_limit hM K hK hbM hc T
  refine ⟨Z,?_⟩
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (continuousLocal_compactLeftLp hM K hK hbM hc T) Z).1 hZ
  have he (n : ℕ) : eLpNorm
      ((continuousLocal_compactLeftLp hM K hK hbM hc T n : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ))-
        (Z : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ))) 2 P=
      eLpNorm (continuousLocal_compactLeftLift P M hc T n-
        (Z : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ))) 2 P :=
    eLpNorm_congr_ae (((continuousLocal_compactLeft_memLp hM K hK hbM hc T n).coeFn_toLp).sub EventuallyEq.rfl)
  simpa only [he] using hh

end
end ProSto.Martingales
