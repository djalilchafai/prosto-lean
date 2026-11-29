import ProSto.Martingales.ContinuousLocalGridEnergy

/-! A uniform actual second-moment bound for finite quadratic sums of an
arbitrary bounded true martingale. This is a prerequisite for the general
quadratic-variation construction, not a Gaussian-only substitution and not
a supplied quadratic-variation convergence contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_gridQuadratic_identity {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) (ω : Ω) :
    (M (a N) ω)^2-(M (a 0) ω)^2=
      2*continuousLocal_gridTransform M a (fun i => M (a i)) N ω+
      continuousLocal_gridQuadraticSum M a N ω := by
  have hh := continuousLocal_simpleLeftSum_quadratic_identity M a ha N (a N) ω
  rw [min_self,min_eq_right (ha (Nat.zero_le N)),
    ← congrFun (continuousLocal_gridLeftTransform_eq M a ha N) ω] at hh
  change (M (a N) ω)^2-(M (a 0) ω)^2=
    2*continuousLocal_gridTransform M a (fun i => M (a i)) N ω+
    continuousLocal_simpleQuadraticSum M a N (a N) ω at hh
  rw [← congrFun (continuousLocal_gridQuadraticSum_eq_clamped M a ha N) ω] at hh
  exact hh

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_gridQuadraticSum_memLp_two (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    MemLp (continuousLocal_gridQuadraticSum M a N) 2 P := by
  have hsquare (t : ℝ≥0) : MemLp (fun ω => (M t ω)^2) 2 P := by
    apply MemLp.of_bound (((hM.stronglyMeasurable t).pow 2).mono (F.le t)).aestronglyMeasurable (K^2)
    filter_upwards [hbM] with ω hω
    change ‖(M t ω)^2‖ ≤ K^2
    rw [Real.norm_eq_abs,abs_sq]
    nlinarith [hω t,abs_nonneg (M t ω),sq_abs (M t ω)]
  have hw := continuousLocal_gridTransform_memLp hM a ha (fun i => M (a i))
    (fun i => hM.stronglyMeasurable _) K K hK hK hbM (hbM.mono (fun ω hω i => hω (a i))) N
  apply MemLp.ae_eq (hf_Lp := ((hsquare (a N)).sub (hsquare (a 0))).sub (hw.const_mul 2))
  apply Eventually.of_forall
  intro ω
  change (M (a N) ω)^2-(M (a 0) ω)^2-2*continuousLocal_gridTransform M a (fun i => M (a i)) N ω=
    continuousLocal_gridQuadraticSum M a N ω
  linarith [continuousLocal_gridQuadratic_identity M a ha N ω]

/-- The constant does not depend on grid length, its mesh, or placement.
Only the actual original martingale bound is an input. -/
theorem continuousLocal_gridQuadratic_secondMoment_bound (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    (∫ ω, (continuousLocal_gridQuadraticSum M a N ω)^2 ∂P) ≤ 10*K^4 := by
  let W := continuousLocal_gridTransform M a (fun i => M (a i)) N
  have hw := continuousLocal_gridTransform_memLp hM a ha (fun i => M (a i))
    (fun i => hM.stronglyMeasurable _) K K hK hK hbM (hbM.mono (fun ω hω i => hω (a i))) N
  have hq := continuousLocal_gridQuadraticSum_memLp_two hM K hK hbM a ha N
  have hpoint : ∀ᵐ ω ∂P, (continuousLocal_gridQuadraticSum M a N ω)^2 ≤ 2*K^4+8*(W ω)^2 := by
    filter_upwards [hbM] with ω hω
    have hn : (M (a N) ω)^2 ≤ K^2 := by nlinarith [hω (a N),abs_nonneg (M (a N) ω),sq_abs (M (a N) ω)]
    have h0 : (M (a 0) ω)^2 ≤ K^2 := by nlinarith [hω (a 0),abs_nonneg (M (a 0) ω),sq_abs (M (a 0) ω)]
    have hd : |(M (a N) ω)^2-(M (a 0) ω)^2| ≤ K^2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (M (a N) ω)],by nlinarith [sq_nonneg (M (a 0) ω)]⟩
    have hds := (sq_le_sq₀ (abs_nonneg ((M (a N) ω)^2-(M (a 0) ω)^2)) (sq_nonneg K)).mpr hd
    rw [sq_abs] at hds
    have he := continuousLocal_gridQuadratic_identity M a ha N ω
    change (M (a N) ω)^2-(M (a 0) ω)^2=2*W ω+continuousLocal_gridQuadraticSum M a N ω at he
    have hqe : continuousLocal_gridQuadraticSum M a N ω=
        (M (a N) ω)^2-(M (a 0) ω)^2-2*W ω := by linarith [he]
    rw [hqe]
    nlinarith [sq_nonneg ((M (a N) ω)^2-(M (a 0) ω)^2+2*W ω)]
  have hbound := continuousLocal_gridLeftEnergy_bound hM K hK hbM a ha N
  calc
    _ ≤ ∫ ω, (2*K^4+8*(W ω)^2) ∂P := integral_mono_ae hq.integrable_sq
      ((integrable_const _).add (hw.integrable_sq.const_mul 8)) hpoint
    _ = 2*K^4+8*(∫ ω, (W ω)^2 ∂P) := by
      rw [integral_add (integrable_const _) (hw.integrable_sq.const_mul 8),integral_const_mul]
      simp [W,integral_const_mul]
    _ ≤ _ := by change (∫ ω, (W ω)^2 ∂P) ≤ K^4 at hbound;linarith

end
end ProSto.Martingales
