import ProSto.Martingales.ContinuousLocalRawIncreasingClockHitting
import ProSto.Martingales.ContinuousLocalLevelHittingBounds

/-! Raw finite announcing candidates for positive level hits of an actually
continuous increasing clock. Infinity and absent level hits are retained;
these candidates are not asserted countably-valued. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 def continuousLocal_clockLowerLevel (a : ℝ) (k : ℕ) : ℝ := a*(1-1/((k : ℝ)+2))

 theorem continuousLocal_clockLowerLevel_pos (a : ℝ) (ha : 0<a) (k : ℕ) :
    0<continuousLocal_clockLowerLevel a k := by
  have hi : (1 : ℝ)/((k : ℝ)+2)<1 := (div_lt_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  exact mul_pos ha (sub_pos.mpr hi)

 theorem continuousLocal_clockLowerLevel_lt (a : ℝ) (ha : 0<a) (k : ℕ) :
    continuousLocal_clockLowerLevel a k<a := by
  have hi : (0 : ℝ)<1/((k : ℝ)+2) := by positivity
  simpa only [continuousLocal_clockLowerLevel,mul_one] using mul_lt_mul_of_pos_left (sub_lt_self (1 : ℝ) hi) ha

 theorem continuousLocal_clockLowerLevel_tendsto (a : ℝ) :
    Tendsto (continuousLocal_clockLowerLevel a) atTop (𝓝 a) := by
  have hi : Tendsto (fun k : ℕ => (1 : ℝ)/((k : ℝ)+2)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert hh using 1
    funext k
    simp only [comp_apply,Nat.cast_add,Nat.cast_one]
    ring
  change Tendsto (fun k : ℕ => a*(1-1/((k : ℝ)+2))) atTop (𝓝 a)
  simpa only [sub_zero,mul_one] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).mul
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hi)

 def continuousLocal_clockAnnouncer {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (k : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  min (brownianLevelHittingTime C (continuousLocal_clockLowerLevel a k) ω) ((k+1 : ℕ) : ℝ≥0)

 theorem continuousLocal_clockAnnouncer_bounded {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (k : ℕ) (ω : Ω) : continuousLocal_clockAnnouncer C a k ω ≤ (((k+1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) := min_le_right _ _

 theorem continuousLocal_clockAnnouncer_ne_top {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (k : ℕ) (ω : Ω) : continuousLocal_clockAnnouncer C a k ω≠⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (continuousLocal_clockAnnouncer_bounded C a k ω)

 theorem continuousLocal_clockAnnouncer_lt {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (a : ℝ) (ha : 0<a)
    (ω : Ω) (hc : Continuous (fun t => C t ω)) (hm : Monotone (fun t => C t ω)) (h0 : C 0 ω=0)
    (k : ℕ) : continuousLocal_clockAnnouncer C a k ω<brownianLevelHittingTime C a ω := by
  have hb := continuousLocal_clockLowerLevel_pos a ha k
  have hba := continuousLocal_clockLowerLevel_lt a ha k
  have hle := continuousLocal_level_hit_mono C ω hc h0 _ _ hb hba.le
  by_cases ht : brownianLevelHittingTime C a ω=⊤
  · rw [ht]
    exact lt_top_iff_ne_top.mpr (continuousLocal_clockAnnouncer_ne_top C a k ω)
  · have hlow := ne_top_of_le_ne_top ht hle
    have hne : brownianLevelHittingTime C (continuousLocal_clockLowerLevel a k) ω≠brownianLevelHittingTime C a ω := by
      intro he
      have hv := brownianLevelHittingTime_hit C (continuousLocal_clockLowerLevel a k) ω hc hlow
      have hw := brownianLevelHittingTime_hit C a ω hc ht
      rw [he] at hv
      exact hba.ne (hv.symm.trans hw)
    exact (min_le_left _ _).trans_lt (lt_of_le_of_ne hle hne)

 theorem continuousLocal_clockAnnouncer_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (C : ℝ≥0 → Ω → ℝ) (hC : StronglyAdapted F C)
    (hc : ∀ ω, Continuous (fun t => C t ω)) (hm : ∀ ω, Monotone (fun t => C t ω))
    (h0 : ∀ ω, C 0 ω=0) (a : ℝ) (ha : 0<a) (k : ℕ) :
    IsStoppingTime F (continuousLocal_clockAnnouncer C a k) :=
  (continuousLocal_rawIncreasingHit_isStoppingTime F C hC hc hm h0 _
    (continuousLocal_clockLowerLevel_pos a ha k).le).min_const ((k+1 : ℕ) : ℝ≥0)

end
end ProSto.Martingales
