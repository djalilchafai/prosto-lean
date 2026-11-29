import ProSto.Basics.StableLevyOriginalWalkBlocks
import ProSto.Basics.StableLevyOrderedFiniteLaws
import ProSto.Brownian.DonskerIndependentJointLimit
import ProSto.Markov.SourceDistributionLawTransport

/-! Actual finite-dimensional limits of the original compensated step
walk, including repeated/zero observation times. The target law is built
from the derived stable increment semigroup. Trajectory tightness and
càdlàg realization are not premises or conclusions of this stage. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

set_option maxHeartbeats 800000 in
theorem stableLevy_original_walk_increment_fdd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) {k : ℕ}
    (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) :
    TendstoInDistribution
      (fun n ω => toLp 2 (fun j : Fin k => stableLevyOriginalBlock X μ a n (u j.castSucc) (u j.succ) ω))
      atTop (fun z : Fin k → ℝ => toLp 2 z) (fun _ => P)
      (stableLevyOrderedIncrementLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one u) := by
  let Q := stableLevyOrderedIncrementLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one u
  have hQ : iIndepFun (fun j : Fin k => fun z : Fin k → ℝ => z j) Q := by
    change iIndepFun (fun j : Fin k => fun z : Fin k → ℝ => z j)
      (Measure.pi (fun j : Fin k => stableLevyProcessMarginal α p h.alpha_pos h.alpha_lt_two
        h.balance_nonneg h.balance_le_one (u j.succ-u j.castSucc)))
    exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  apply ProSto.Brownian.donsker_independent_joint_limit P Q _ (fun j z => z j)
    (fun n => stableLevy_original_block_row_independent P X hm hi μ a u hu n) hQ
  intro j
  have hj := stableLevy_original_block_limit P X hm μ hi hl h a ha
    (u j.castSucc) (u j.succ) (hu (Fin.castSucc_le_succ j))
  have hL := stableLevyFiniteIncrementLaw_eval α p h.alpha_pos h.alpha_lt_two
    h.balance_nonneg h.balance_le_one (fun j : Fin k => u j.succ-u j.castSucc) j
  exact ProSto.Markov.sourceDistribution_retarget_law P _ Q _ id (fun z => z j) hj
    (measurable_pi_apply j).aemeasurable
    (by simpa only [Measure.map_id,Q,stableLevyOrderedIncrementLaw] using hL.map_eq.symm)

theorem stableLevy_original_walk_fdd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) {k : ℕ}
    (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0) :
    TendstoInDistribution
      (fun n ω => toLp 2 (fun j : Fin (k+1) => stableLevyOriginalWalk X μ a n (u j) ω))
      atTop (fun z : Fin k → ℝ => toLp 2 (stableLevyCumulativeVector z)) (fun _ => P)
      (stableLevyOrderedIncrementLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one u) := by
  let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k+1)) :=
    fun z => toLp 2 (stableLevyCumulativeVector z.ofLp)
  have hg : Continuous g := (PiLp.continuous_toLp 2 (fun _ : Fin (k+1) => ℝ)).comp
    ((stableLevyCumulativeVector_continuous k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)))
  have hh := (stableLevy_original_walk_increment_fdd P X hm μ hi hl h a ha u hu).continuous_comp hg
  have he (n : ℕ) (ω : Ω) :
      stableLevyCumulativeVector (fun j : Fin k => stableLevyOriginalBlock X μ a n
        (u j.castSucc) (u j.succ) ω) = fun j => stableLevyOriginalWalk X μ a n (u j) ω := by
    have hd : (fun j : Fin k => stableLevyOriginalBlock X μ a n (u j.castSucc) (u j.succ) ω) =
        fun j => stableLevyOriginalWalk X μ a n (u j.succ) ω-
          stableLevyOriginalWalk X μ a n (u j.castSucc) ω := by
      funext j
      exact stableLevyOriginalBlock_eq_difference X μ a n _ _ (hu (Fin.castSucc_le_succ j)) ω
    rw [hd]
    funext j
    rw [stableLevyCumulativeVector_telescope (fun j => stableLevyOriginalWalk X μ a n (u j) ω) j,hu0,stableLevyOriginalWalk_zero_time,sub_zero]
  apply TendstoInDistribution.congr (h := hh)
  · intro n
    filter_upwards [] with ω
    change toLp 2 (stableLevyCumulativeVector _) = toLp 2 _
    rw [he]
  · filter_upwards [] with z
    rfl

end ProSto.Basics
