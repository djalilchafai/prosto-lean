import ProSto.Brownian.EnglishHittingContinuousMeasurability
import ProSto.Brownian.BmreflecSupremumReflection

/-! Closed-level hitting times of actual everywhere-continuous adapted
processes are stopping times without completeness or right-continuity of
the filtration. This is used only after internally deriving continuous
versions, not by silently strengthening a source AE path hypothesis. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_levelHit_isStoppingTime_of_continuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hm : Adapted F M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) (a : ℝ) :
    IsStoppingTime F (brownianLevelHittingTime M a) := by
  intro t
  change MeasurableSet[F t] {ω | brownianLevelHittingTime M a ω ≤ (t : ℝ≥0∞)}
  let U (s : ℝ≥0) (ω : Ω) := M (min s t) ω
  have hU (s : ℝ≥0) : Measurable[F t] (U s) := (hm _).mono (F.mono (min_le_right s t)) le_rfl
  have hUc (ω : Ω) : Continuous (fun s => U s ω) := (hc ω).comp (continuous_id.min continuous_const)
  have he : {ω | brownianLevelHittingTime M a ω ≤ t}={ω | brownianLevelHittingTime U a ω ≤ t} := by
    ext ω
    rw [mem_ofPred_eq,mem_ofPred_eq,brownianLevelHittingTime_le_iff M a ω t (hc ω),
      brownianLevelHittingTime_le_iff U a ω t (hUc ω)]
    constructor <;> rintro ⟨s,hs,he⟩ <;> refine ⟨s,hs,?_⟩
    · simpa only [U,min_eq_left hs] using he
    · simpa only [U,min_eq_left hs] using he
  rw [he]
  let : MeasurableSpace Ω := F t
  exact (source_levelHit_measurable_of_continuous U hU hUc a) measurableSet_Iic

lemma itoSource_monotone_levelHit_cap_bound {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous (fun t => A t ω))
    (hm : Monotone (fun t => A t ω)) (h0 : A 0 ω=0)
    {b : ℝ} (hb : 0 < b) (R : ℝ≥0) :
    A (min (brownianLevelHittingTime A b ω) (R : ℝ≥0∞)).toNNReal ω ≤ b := by
  let τ := brownianLevelHittingTime A b ω
  by_cases hτ : τ ≤ (R : ℝ≥0∞)
  · have hfin : τ ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
    rw [min_eq_left hτ]
    exact (brownianLevelHittingTime_hit A b ω hc hfin).le
  · have hRτ : (R : ℝ≥0∞) ≤ τ := (lt_of_not_ge hτ).le
    rw [min_eq_right hRτ,ENNReal.toNNReal_coe]
    by_contra hbad
    have hhit : τ ≤ (R : ℝ≥0∞) := by
      rw [brownian_hit_le_iff_sup_of_zero A b hb.le ω R hc h0]
      have hsup : A R ω ≤ pathSupremum (B := A) R ω :=
        le_csSup ((isCompact_Icc.image hc).bddAbove) ⟨R,⟨bot_le,le_rfl⟩,rfl⟩
      exact (lt_of_not_ge hbad).le.trans hsup
    exact hτ hhit

lemma itoSource_monotone_before_hit_of_value_lt {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous (fun t => A t ω))
    (hm : Monotone (fun t => A t ω)) {b : ℝ} (R : ℝ≥0) (hR : A R ω < b) :
    (R : ℝ≥0∞) < brownianLevelHittingTime A b ω := by
  by_contra hn
  have hh : brownianLevelHittingTime A b ω ≤ (R : ℝ≥0∞) := le_of_not_gt hn
  have hfin : brownianLevelHittingTime A b ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hh
  have ht : (brownianLevelHittingTime A b ω).toNNReal ≤ R :=
    ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hfin).trans_le hh)
  have hv := hm ht
  change A (brownianLevelHittingTime A b ω).toNNReal ω ≤ A R ω at hv
  rw [brownianLevelHittingTime_hit A b ω hc hfin] at hv
  exact (not_le.mpr hR) hv

end
end ProSto.Brownian
