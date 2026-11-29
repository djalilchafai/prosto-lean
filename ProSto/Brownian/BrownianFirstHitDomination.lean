import ProSto.Brownian.BrownianLevelHittingTime

/-! Deterministic bound used in the printed `bmhit` stopped-exponential DCT.
Continuity and starting below the level derive the pre-hit bound. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

lemma brownian_before_first_hit_le {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (h0 : B 0 ω ≤ a)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) ≤ brownianLevelHittingTime B a ω) :
    B t ω ≤ a := by
  by_contra hnot
  have ha : a < B t ω := lt_of_not_ge hnot
  have hbetween : a ∈ uIcc (B 0 ω) (B t ω) := by
    change min (B 0 ω) (B t ω) ≤ a ∧ a ≤ max (B 0 ω) (B t ω)
    exact ⟨(min_le_left _ _).trans h0, ha.le.trans (le_max_right _ _)⟩
  obtain ⟨r, hr, hre⟩ := intermediate_value_uIcc hc.continuousOn hbetween
  have hrt : r ≤ t := by
    simpa only [max_eq_right (show (0 : ℝ≥0) ≤ t from zero_le)] using hr.2
  have hrne : r ≠ t := by intro he; subst r; exact ha.ne hre.symm
  have hlt : (r : ℝ≥0∞) < t := ENNReal.coe_lt_coe.mpr (lt_of_le_of_ne hrt hrne)
  have hle := brownianLevelHittingTime_le_of_hit B a ω r hre
  exact (not_lt_of_ge (ht.trans hle)) hlt

lemma brownian_stopped_exponential_bound {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (h0 : B 0 ω ≤ a)
    (c : ℝ) (hcpos : 0 ≤ c) (R : ℝ≥0) :
    ‖Real.exp (c * B (min (brownianLevelHittingTime B a ω) R).toNNReal ω -
      c^2 * ((min (brownianLevelHittingTime B a ω) R).toNNReal : ℝ) / 2)‖ ≤
      Real.exp (c*a) := by
  have hfinite : min (brownianLevelHittingTime B a ω) (R : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have htime : (((min (brownianLevelHittingTime B a ω) R).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
      brownianLevelHittingTime B a ω := by
    rw [ENNReal.coe_toNNReal hfinite]
    exact min_le_left _ _
  have hv := brownian_before_first_hit_le B a ω hc h0 _ htime
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hnonneg : 0 ≤ ((min (brownianLevelHittingTime B a ω) R).toNNReal : ℝ) :=
    (min (brownianLevelHittingTime B a ω) R).toNNReal.property
  nlinarith [mul_le_mul_of_nonneg_left hv hcpos,
    mul_nonneg (sq_nonneg c) hnonneg]
end ProSto.Brownian
