import ProSto.Brownian.BrownianFirstHitDomination
import ProSto.Brownian.BrownianCompletedLevelHitting

/-! Actual two-sided Brownian interval exits for the iid LIL embedding.
The exit is the minimum of the two actual first level hits, with the original
infinity convention. Finiteness, terminal endpoints, stopping and pre-exit
path bounds are derived here. Exit probabilities and expected duration are
subsequent stages, not hypotheses of these statements.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILIntervalExit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0)
    (ω : Ω) : ℝ≥0∞ :=
  min (brownianLevelHittingTime B (-(a : ℝ)) ω) (brownianLevelHittingTime B b ω)

theorem iidRealLIL_before_first_hit_ge {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (h0 : a ≤ B 0 ω)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) ≤ brownianLevelHittingTime B a ω) :
    a ≤ B t ω := by
  by_contra hnot
  have ha : B t ω < a := lt_of_not_ge hnot
  have hbetween : a ∈ uIcc (B 0 ω) (B t ω) := by
    change min (B 0 ω) (B t ω) ≤ a ∧ a ≤ max (B 0 ω) (B t ω)
    exact ⟨(min_le_right _ _).trans ha.le, h0.trans (le_max_left _ _)⟩
  obtain ⟨r, hr, hre⟩ := intermediate_value_uIcc hc.continuousOn hbetween
  have hrt : r ≤ t := by simpa using hr.2
  have hrne : r ≠ t := by intro he; subst r; exact ha.ne hre
  have hlt : (r : ℝ≥0∞) < t := ENNReal.coe_lt_coe.mpr (lt_of_le_of_ne hrt hrne)
  exact (not_lt_of_ge (ht.trans (brownianLevelHittingTime_le_of_hit B a ω r hre))) hlt

theorem iidRealLILIntervalExit_bounds {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (h0 : B 0 ω = 0)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) ≤ iidRealLILIntervalExit B a b ω) :
    -(a : ℝ) ≤ B t ω ∧ B t ω ≤ b := by
  constructor
  · exact iidRealLIL_before_first_hit_ge B _ ω hc (by rw [h0]; simp)
      t (ht.trans (min_le_left _ _))
  · exact brownian_before_first_hit_le B _ ω hc (by rw [h0]; exact b.property)
      t (ht.trans (min_le_right _ _))

theorem iidRealLILIntervalExit_finite_endpoints {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) :
    ∀ᵐ ω ∂P, iidRealLILIntervalExit B a b ω < ∞ ∧
      (B (iidRealLILIntervalExit B a b ω).toNNReal ω = -(a : ℝ) ∨
        B (iidRealLILIntervalExit B a b ω).toNNReal ω = b) := by
  filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
  refine ⟨lt_of_le_of_lt (min_le_left _ _) (hω (-(a : ℝ))).1, ?_⟩
  by_cases he : brownianLevelHittingTime B (-(a : ℝ)) ω ≤ brownianLevelHittingTime B b ω
  · left
    simpa only [iidRealLILIntervalExit, min_eq_left he] using (hω (-(a : ℝ))).2
  · right
    simpa only [iidRealLILIntervalExit, min_eq_right (le_of_not_ge he)] using (hω (b : ℝ)).2

theorem iidRealLILIntervalExit_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable[F t] (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (a b : ℝ≥0) : IsStoppingTime F (iidRealLILIntervalExit B a b) := by
  exact (brownianLevelHittingTime_isStoppingTime P F hF B hm hc (-(a : ℝ))).min
    (brownianLevelHittingTime_isStoppingTime P F hF B hm hc b)

end ProSto.Basics
