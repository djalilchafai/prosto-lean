import ProSto.Martingales.SimpleWalkOneStepRepresentation

/-!
# Finite sign histories give integrability of the source interpolation

Source: `ch-martingales.tex:martrepr`, the Doob–Dynkin two-point proof.
The two past-measurable interpolation branches are integrable because the
past has only finitely many sign histories almost surely. No moment bound
on the auxiliary Doob–Dynkin factor is imposed.
-/
open MeasureTheory
noncomputable section
namespace ProSto.Martingales

/-- Every measurable function of a finite sign history is integrable. -/
theorem simpleWalk_finitePast_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} (past : Ω → Fin n → ℝ) (F : (Fin n → ℝ) → ℝ)
    (hSign : ∀ᵐ ω ∂μ, ∀ i, past ω i = -1 ∨ past ω i = 1)
    (hF : AEStronglyMeasurable (fun ω => F (past ω)) μ) :
    Integrable (fun ω => F (past ω)) μ := by
  classical
  let path : (Fin n → Bool) → Fin n → ℝ := fun b i => if b i then 1 else -1
  apply Integrable.of_bound hF (∑ b : Fin n → Bool, ‖F (path b)‖)
  filter_upwards [hSign] with ω hω
  let b : Fin n → Bool := fun i => decide (past ω i = 1)
  have hp : past ω = path b := by
    funext i
    rcases hω i with hm | hp
    · simp [path, b, hm]
    · simp [path, b, hp]
  rw [hp]
  exact Finset.single_le_sum (fun b _ => norm_nonneg (F (path b))) (Finset.mem_univ b)

/-- The source's auxiliary average has no additional integrability premise. -/
theorem simpleWalk_interpolation_average_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} (past : Ω → Fin n → ℝ) (Z M : Ω → ℝ)
    (hpast : Measurable past)
    (hM : Measurable[
      (inferInstance : MeasurableSpace ((Fin n → ℝ) × ℝ)).comap
        (fun ω => (past ω, Z ω))] M)
    (hsign : ∀ᵐ ω ∂μ, ∀ i, past ω i = -1 ∨ past ω i = 1) :
    Integrable (fun ω =>
      (simpleWalkDoobDynkinFactor past Z M hM (past ω, (1 : ℝ)) +
        simpleWalkDoobDynkinFactor past Z M hM (past ω, (-1 : ℝ))) / 2) μ := by
  obtain ⟨_, _, hm, hp⟩ := simpleWalkDoobDynkinFactor_spec past Z M hM
  apply simpleWalk_finitePast_integrable μ past
    (fun x => (simpleWalkDoobDynkinFactor past Z M hM (x, (1 : ℝ)) +
      simpleWalkDoobDynkinFactor past Z M hM (x, (-1 : ℝ))) / 2) hsign
  exact (((hp.add hm).div_const 2).mono (simpleWalkPastSigma_le past hpast)
    le_rfl).aestronglyMeasurable

end ProSto.Martingales
