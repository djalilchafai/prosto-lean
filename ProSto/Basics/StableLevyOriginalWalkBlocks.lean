import ProSto.Basics.StableLevyOriginalWalkMarginals
import ProSto.Basics.StableLevyIndependentGroups
import ProSto.Brownian.DonskerBlockVectors

/-! Original iid block limits with the row's actual normalization and
compensation. Repeated observation times produce actual empty blocks. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Brownian

def stableLevyOriginalBlock {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range (donskerFloorClock n t-donskerFloorClock n s),
      X (donskerFloorClock n s+k) ω)/a n-
    ((donskerFloorClock n t-donskerFloorClock n s : ℕ) : ℝ)*
      stableDomainContinuousCenteringMean μ a n

theorem stableLevyOriginalBlock_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (s t : ℝ≥0) : Measurable (stableLevyOriginalBlock X μ a n s t) :=
  ((Finset.measurable_sum _ (fun k _ => hm _)).div_const _).sub_const _

theorem stableLevyOriginalBlock_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P) (a : ℕ → ℝ)
    (n : ℕ) (s t : ℝ≥0) (θ : ℝ) :
    charFun (P.map (stableLevyOriginalBlock X μ a n s t)) θ =
      (Complex.exp (-((θ*stableDomainContinuousCenteringMean μ a n : ℝ) : ℂ)*Complex.I)*
        charFun μ (θ/a n))^(donskerFloorClock n t-donskerFloorClock n s) := by
  have hshift : iIndepFun (fun k => X (donskerFloorClock n s+k)) P :=
    hi.precomp (fun _ _ h => Nat.add_left_cancel h)
  exact stableDomainContinuousNormalizedSum_characteristic P
    (fun k => X (donskerFloorClock n s+k)) (fun _ => hm _) μ hshift (fun _ => hl _)
    (fun _ => a n) (donskerFloorClock n t-donskerFloorClock n s) θ

theorem stableLevy_original_block_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (s t : ℝ≥0) (hst : s ≤ t) :
    TendstoInDistribution (fun n => stableLevyOriginalBlock X μ a n s t) atTop id
      (fun _ => P) (stableLevyProcessMarginal α p h.alpha_pos h.alpha_lt_two
        h.balance_nonneg h.balance_le_one (t-s)) := by
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (stableLevyOriginalBlock_measurable X hm μ a n s t).aemeasurable
  · exact measurable_id.aemeasurable
  · intro θ
    rw [Measure.map_id,stableLevyProcessMarginal_characteristic]
    simp_rw [stableLevyOriginalBlock_characteristic P X hm μ hi hl a]
    have hχ := stableDomain_fourier_exponent_limit μ h a ha θ
    simp_rw [stableDomain_scaled_continuous_fourier_identity] at hχ
    have hcenter := stableDomain_characteristic_centering_limit
      (fun n => charFun μ (θ/a n)) (stableDomainContinuousCenteringMean μ a) θ
      (stableLevyContinuousCharacteristicExponent α p θ)
      (stableDomainContinuousCenteringMean_tendsto_zero μ a ha.diverges)
      (stableDomainContinuousCenteringMean_square_zero μ h a ha) hχ
    have hh := stableLevy_varying_characteristic_powers _ _ _ _ hcenter
      (donsker_floor_block_ratio s t hst)
    simpa only [NNReal.coe_sub hst] using hh

theorem stableLevyOriginalBlock_eq_difference {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (s t : ℝ≥0) (hst : s ≤ t) (ω : Ω) :
    stableLevyOriginalBlock X μ a n s t ω =
      stableLevyOriginalWalk X μ a n t ω-stableLevyOriginalWalk X μ a n s ω := by
  unfold stableLevyOriginalBlock stableLevyOriginalWalk
  rw [← Finset.sum_Ico_eq_sum_range (fun k => X k ω),Finset.sum_Ico_eq_sub _ (donskerFloorClock_mono n hst),
    Nat.cast_sub (donskerFloorClock_mono n hst)]
  ring

set_option maxHeartbeats 800000 in
theorem stableLevy_original_block_row_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P) (μ : Measure ℝ) (a : ℕ → ℝ)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (n : ℕ) :
    iIndepFun (fun j : Fin k => stableLevyOriginalBlock X μ a n (u j.castSucc) (u j.succ)) P := by
  have hh := stableLevy_disjoint_sums_independent P X hm hi
    (fun j : Fin k => Finset.Ico (donskerFloorClock n (u j.castSucc)) (donskerFloorClock n (u j.succ)))
    (donsker_ordered_block_sets_disjoint u hu n)
  have hd := hh.comp (fun j y => y/a n-
    ((donskerFloorClock n (u j.succ)-donskerFloorClock n (u j.castSucc) : ℕ) : ℝ)*
      stableDomainContinuousCenteringMean μ a n) (fun _ => by fun_prop)
  have he : (fun j : Fin k => fun ω => (∑ z ∈ Finset.Ico
      (donskerFloorClock n (u j.castSucc)) (donskerFloorClock n (u j.succ)), X z ω)/a n-
      ((donskerFloorClock n (u j.succ)-donskerFloorClock n (u j.castSucc) : ℕ) : ℝ)*
        stableDomainContinuousCenteringMean μ a n) =
      (fun j : Fin k => stableLevyOriginalBlock X μ a n (u j.castSucc) (u j.succ)) := by
    funext j ω
    unfold stableLevyOriginalBlock
    rw [Finset.sum_Ico_eq_sum_range (fun z => X z ω)]
  have hfinal : iIndepFun (fun j : Fin k => fun ω => (∑ z ∈ Finset.Ico
      (donskerFloorClock n (u j.castSucc)) (donskerFloorClock n (u j.succ)), X z ω)/a n-
      ((donskerFloorClock n (u j.succ)-donskerFloorClock n (u j.castSucc) : ℕ) : ℝ)*
        stableDomainContinuousCenteringMean μ a n) P := hd
  rw [he] at hfinal
  exact hfinal

end ProSto.Basics
