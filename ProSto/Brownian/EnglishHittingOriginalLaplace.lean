import ProSto.Brownian.EnglishReflectionHittingDensity
import ProSto.Brownian.SourceLevelHitLaplaceTransform
import ProSto.Brownian.SourceHitLaplaceInversion

/-! The first-hit Laplace integral on the actual probability space, including
incomplete spaces and the zero Laplace parameter. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProSto.Brownian

theorem english_hitting_original_laplace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a : ℝ) (ha : 0 < a) (l : ℝ≥0) :
    let T := brownianLevelHittingTime B a
    Integrable (fun ω => levelHitLaplaceWeight l (T ω)) P ∧
      (∫ ω, levelHitLaplaceWeight l (T ω) ∂P) = Real.exp (-a * Real.sqrt (2*(l:ℝ))) := by
  let T := brownianLevelHittingTime B a
  let g := fun x : ℝ => Real.exp (-(l:ℝ)*x)
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hT := source_levelHit_aemeasurable P B hm hB.cont a
  have hr : HasLaw (brownianLevelHittingReal B a) (levyGaussianInverseLaw a) P :=
    ⟨ENNReal.measurable_toReal.comp_aemeasurable hT,
      (english_actual_hit_inverse_chi_square_gamma P B hB hm a).2.1⟩
  have hw : (fun ω => levelHitLaplaceWeight l (T ω)) =ᵐ[P] g ∘ brownianLevelHittingReal B a :=
    ((english_hit_actual_extended_inverse_square P B hB hm a).1).mono fun ω hω => by
      simp only [T,levelHitLaplaceWeight,ite_eq_right hω.ne]; rfl
  have hi : Integrable (g ∘ brownianLevelHittingReal B a) P := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (hgm.comp_aemeasurable hr.aemeasurable).aestronglyMeasurable
    filter_upwards with ω
    change ‖Real.exp (-(l:ℝ) * (T ω).toReal)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l.2) ENNReal.toReal_nonneg
  refine ⟨hi.congr hw.symm,(integral_congr_ae hw).trans ?_⟩
  rw [hr.integral_comp hgm.aestronglyMeasurable,levyGaussianInverseLaw,
    integral_map (show Measurable (levyInverseSquare a) from by unfold levyInverseSquare; fun_prop).aemeasurable
      hgm.aestronglyMeasurable]
  exact levy_inverse_square_laplace a ha l l.2

theorem english_hitting_original_time_scale (a : ℝ) (ha : 0 < a) (t : ℝ≥0) :
    Real.sqrt (t : ℝ) = a ↔ (t : ℝ) = a^2 := by
  constructor
  · intro h
    exact (Real.sq_sqrt (show 0 ≤ (t : ℝ) from t.2)).symm.trans (congrArg (fun x : ℝ => x^2) h)
  · intro h
    rw [h, Real.sqrt_sq ha.le]

end ProSto.Brownian
