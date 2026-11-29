import ProSto.Brownian.BmhitFullSourceTheorem
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The positive-level first-hit Laplace transform, French Brownian lines 719–723. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProSto.Brownian

/-- Exponential weight at an extended hitting time. At infinity a positive
Laplace parameter gives zero, while the zero parameter gives one everywhere. -/
noncomputable def levelHitLaplaceWeight (l : ℝ≥0) (t : ℝ≥0∞) : ℝ :=
  if t = ∞ then (if l = 0 then 1 else 0) else Real.exp (-(l : ℝ) * t.toReal)

/-- The transform on the original French Brownian probability space. The time
inside the integral is the literal extended infimum of all level-hit times. -/
theorem IsFrenchSourceBrownian.first_hit_laplace_transform
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (a : ℝ) (ha : 0 < a) :
    let T := fun ω => ⨅ t : ℝ≥0, ⨅ (_ : B t ω 0 = a), (t : ℝ≥0∞)
    Measurable T ∧ (∀ᵐ ω ∂P, T ω < ∞ ∧ B (T ω).toNNReal ω 0 = a) ∧
      ∀ l : ℝ≥0, Integrable (fun ω => levelHitLaplaceWeight l (T ω)) P ∧
        (∫ ω, levelHitLaplaceWeight l (T ω) ∂P) =
          Real.exp (-a * Real.sqrt (2 * (l : ℝ))) := by
  let X := fun t ω => B t ω 0
  let T := brownianLevelHittingTime X a
  have he : (fun ω => ⨅ t : ℝ≥0, ⨅ (_ : B t ω 0 = a), (t : ℝ≥0∞)) = T :=
    funext fun ω => (brownianLevelHittingTime_eq_iInf X a ω).symm
  have heω (ω : Ω) : (⨅ t : ℝ≥0, ⨅ (_ : B t ω 0 = a), (t : ℝ≥0∞)) = T ω := congrFun he ω
  dsimp only
  simp only [heω]
  have hX : IsBrownianReal X P :=
    hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  obtain ⟨hT, htr, hhit, hlap, _⟩ := bmhit_full_source_theorem P F hF X hX hm a ha
  refine ⟨hT, hhit, ?_⟩
  intro l
  let g := fun ω => Real.exp (-(l : ℝ) * brownianLevelHittingReal X a ω)
  have hw : (fun ω => levelHitLaplaceWeight l (T ω)) =ᵐ[P] g := by
    filter_upwards [hhit] with ω hω
    unfold levelHitLaplaceWeight
    rw [ite_eq_right hω.1.ne]
    rfl
  have hg : Integrable g P := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (Real.measurable_exp.comp (measurable_const.mul htr)).aestronglyMeasurable
    filter_upwards with ω
    change ‖Real.exp (-(l : ℝ) * brownianLevelHittingReal X a ω)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l.property) (ENNReal.toReal_nonneg)
  exact ⟨hg.congr hw.symm, (integral_congr_ae hw).trans (hlap l l.property)⟩

end ProSto.Brownian
