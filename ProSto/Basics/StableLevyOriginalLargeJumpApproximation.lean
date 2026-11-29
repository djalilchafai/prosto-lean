import ProSto.Basics.StableLevyOriginalJumpDecomposition
import ProSto.Basics.StableLevyOriginalSmallJumpProbability
import ProSto.Basics.StableLevyJ1ActualTrajectoryLaws
import ProSto.Basics.StableLevyJointFourierTrajectoryLawUniqueness

/-! Derived J1 approximation of the actual original step walk by its
actual compensated large-jump walk. This is a vanishing-cutoff probability
estimate, not a claim of fixed-cutoff or full trajectory convergence. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalLargeJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) : Ω → StableLevyJ1Path :=
  stableLevyJ1ProcessTrajectory (stableLevyOriginalLargeWalk X μ a ε n)
    (stableLevyOriginalLargeWalk_isCadlag X μ a ε n) T

theorem stableLevyOriginalLargeJ1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) :
    Measurable (stableLevyOriginalLargeJ1Trajectory X μ a ε n T) :=
  stableLevyJ1ProcessTrajectory_measurable _ _ (stableLevyOriginalLargeWalk_measurable X hm μ a ε n) T

theorem stableLevyOriginal_large_J1_distance_event_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) (r : ℝ) :
    MeasurableSet {ω | r < dist (stableLevyOriginalJ1Trajectory X μ a n T ω)
      (stableLevyOriginalLargeJ1Trajectory X μ a ε n T ω)} :=
  measurableSet_lt measurable_const
    ((stableLevyOriginalJ1Trajectory_measurable X hm μ a n T).dist
      (stableLevyOriginalLargeJ1Trajectory_measurable X hm μ a ε n T))

theorem stableLevyOriginal_large_J1_distance_zero_row {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (T : ℝ≥0) (ω : Ω) :
    dist (stableLevyOriginalJ1Trajectory X μ a 0 T ω)
      (stableLevyOriginalLargeJ1Trajectory X μ a ε 0 T ω) = 0 := by
  apply dist_eq_zero.mpr
  apply StableLevyJ1Path.ext
  funext t
  exact (stableLevyOriginalWalk_zero_row X μ a _ ω).trans
    (stableLevyOriginalLargeWalk_zero_row X μ a ε _ ω).symm

theorem stableLevyOriginal_large_J1_distance_event_subset {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2) (n : ℕ) (T : ℝ≥0)
    (r : ℝ) (hr : 0 ≤ r) :
    {ω | r < dist (stableLevyOriginalJ1Trajectory X μ a n T ω)
      (stableLevyOriginalLargeJ1Trajectory X μ a ε n T ω)} ⊆
      stableLevyOriginalSmallBadEvent X μ a ε n T r := by
  intro ω hω
  by_contra hbad
  have hb : ∀ t : ℝ≥0,t ≤ T → |stableLevyOriginalSmallWalk X μ a ε n t ω| ≤ r := by
    intro t ht
    exact le_of_not_gt (fun hh => hbad ⟨t,ht,hh⟩)
  have hd : dist (stableLevyOriginalJ1Trajectory X μ a n T ω)
      (stableLevyOriginalLargeJ1Trajectory X μ a ε n T ω) ≤ r := by
    apply stableLevyJ1_dist_le_of_uniform_bound _ _ r hr
    intro t
    change dist (stableLevyOriginalWalk X μ a n (stableLevyJ1ScaledTime T t) ω)
      (stableLevyOriginalLargeWalk X μ a ε n (stableLevyJ1ScaledTime T t) ω) ≤ r
    rw [stableLevyOriginal_walk_decomposition X μ a ε hε0 hε n]
    rw [Real.dist_eq,add_sub_cancel_left]
    apply hb
    change T*⟨t.val,t.property.1⟩ ≤ T
    exact mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ T from bot_le) (show (⟨t.val,t.property.1⟩ : ℝ≥0) ≤ 1 from t.property.2)
  exact (not_lt.mpr hd) hω

theorem stableLevy_original_large_J1_approximation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (T : ℝ≥0) (r η : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∃ ε₀ : ℝ,0 < ε₀ ∧ ε₀ ≤ 1/2 ∧ ∀ ε : ℝ,0 < ε → ε ≤ ε₀ →
      ∀ᶠ n : ℕ in atTop,P {ω | r < dist (stableLevyOriginalJ1Trajectory X μ a n T ω)
        (stableLevyOriginalLargeJ1Trajectory X μ a ε n T ω)} ≤ ENNReal.ofReal η := by
  obtain ⟨δ,hδ,hδ1,hsmall⟩ := stableLevy_original_small_jump_probability_uniform P X hm μ hi hl h a ha T r η hr hη
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),min_le_right _ _,fun ε hε hεδ => ?_⟩
  filter_upwards [hsmall ε hε (hεδ.trans (min_le_left _ _))] with n hn
  exact (measure_mono (stableLevyOriginal_large_J1_distance_event_subset X μ a ε hε.le
    (hεδ.trans (min_le_right _ _)) n T r hr.le)).trans hn

end ProSto.Basics
