import ProSto.Martingales.ContinuousLocalCausalDiffuseClockIdentification
import ProSto.Martingales.ContinuousLocalRawIncreasingClockHitting
import ProSto.Martingales.ContinuousLocalLevelHittingBounds

/-! Actual clock-level stopping times and a localizing sequence in an
arbitrary original filtration, derived from the raw continuous clock clips.
No pullback of an auxiliary completed stopping time is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 def continuousLocal_originalClockLevelTime {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (n : ℕ) : Ω → ℝ≥0∞ :=
  brownianLevelHittingTime (continuousLocal_causalDiffuseClock A ((n : ℝ)+2)) ((n : ℝ)+1)

 theorem continuousLocal_clippedClockHit_eq {Ω : Type*} (A C : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (K a : ℝ) (haK : a < K) (he : ∀ t, C t ω=min K (A t ω)) :
    brownianLevelHittingTime C a ω=brownianLevelHittingTime A a ω := by
  classical
  have hh (t : ℝ≥0) : C t ω=a ↔ A t ω=a := by
    rw [he t]
    constructor
    · intro h
      rcases min_cases K (A t ω) with hleft | hright
      · exact False.elim (haK.ne (h.symm.trans hleft.1))
      · exact hright.1.symm.trans h
    · intro h
      rw [h,min_eq_right haK.le]
  unfold brownianLevelHittingTime
  simp_rw [hh]

 theorem continuousLocal_originalClockLevelTime_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A) (n : ℕ) :
    IsStoppingTime F (continuousLocal_originalClockLevelTime A n) :=
  continuousLocal_rawIncreasingHit_isStoppingTime F _
    (continuousLocal_causalDiffuseClock_adapted F A ha _ (by positivity))
    (continuousLocal_causalDiffuseClock_continuous A _)
    (continuousLocal_causalDiffuseClock_monotone A _)
    (continuousLocal_causalDiffuseClock_zero A _) _ (by positivity)

 theorem continuousLocal_originalClockLevelTime_eq_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, continuousLocal_originalClockLevelTime A n ω=
      brownianLevelHittingTime A ((n : ℝ)+1) ω := by
  have he : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t,
      continuousLocal_causalDiffuseClock A ((n : ℝ)+2) t ω=min ((n : ℝ)+2) (A t ω) :=
    fun n => (continuousLocal_actualQV_causalContinuousClip hA _ (by positivity)).2.2.2.2
  filter_upwards [ae_all_iff.mpr he] with ω hω
  intro n
  exact continuousLocal_clippedClockHit_eq A _ ω _ _ (by linarith) (hω n)

 def continuousLocal_originalClockLocalizers {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) : SourceContinuousLocalizingSequence F P where
  time := continuousLocal_originalClockLevelTime A
  stopping := continuousLocal_originalClockLevelTime_stopping F A hA.adapted
  monotone_ae := by
    filter_upwards [continuousLocal_originalClockLevelTime_eq_ae hA,hA.continuous_ae,hA.zero_ae]
      with ω he hc h0
    intro n m hnm
    change (continuousLocal_originalClockLevelTime A n ω : ℝ≥0∞) ≤ continuousLocal_originalClockLevelTime A m ω
    rw [he n,he m]
    exact continuousLocal_level_hit_mono A ω hc h0 _ _ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hnm 1)
  diverges_ae := by
    filter_upwards [continuousLocal_originalClockLevelTime_eq_ae hA,hA.continuous_ae] with ω he hc
    intro t
    change ∀ᶠ n in atTop, (t : ℝ≥0∞) ≤ continuousLocal_originalClockLevelTime A n ω
    filter_upwards [continuousLocal_level_times_escape A ω hc t] with n hn
    rw [he n]
    exact hn

end
end ProSto.Martingales
