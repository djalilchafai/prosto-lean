import ProSto.Brownian.BrownianLevelHittingTime

/-! Deterministic first-hit bounds used for actual bounded localization.
They apply to arbitrary continuous paths, not only Brownian paths, and keep
empty hit sets at infinity. No desired clock/boundedness contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_level_before_bound {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (h0 : X 0 ω=0)
    (a : ℝ) (ha : 0 < a) (u : ℝ≥0)
    (hu : (u : ℝ≥0∞) ≤ brownianLevelHittingTime X a ω) : X u ω ≤ a := by
  by_contra hbad
  have hau : a < X u ω := lt_of_not_ge hbad
  have hbetween : a ∈ uIcc (X 0 ω) (X u ω) := by
    rw [h0]
    change min (0 : ℝ) (X u ω) ≤ a ∧ a ≤ max (0 : ℝ) (X u ω)
    rw [min_eq_left (ha.le.trans hau.le),max_eq_right (ha.le.trans hau.le)]
    exact ⟨ha.le,hau.le⟩
  obtain ⟨r,hr,hra⟩ := intermediate_value_uIcc hc.continuousOn hbetween
  have hr' : r ∈ Icc (0 : ℝ≥0) u := by simpa only [uIcc_of_le (show (0 : ℝ≥0) ≤ u from bot_le)] using hr
  have hne : r ≠ u := by
    intro he
    subst r
    exact (ne_of_gt hau) hra
  have hru : r < u := lt_of_le_of_ne hr'.2 hne
  have hHit := brownianLevelHittingTime_le_of_hit X a ω r hra
  exact (not_lt_of_ge hu) (hHit.trans_lt (ENNReal.coe_lt_coe.mpr hru))

lemma continuousLocal_level_hit_mono {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (h0 : X 0 ω=0)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    brownianLevelHittingTime X a ω ≤ brownianLevelHittingTime X b ω := by
  by_cases hb : brownianLevelHittingTime X b ω=∞
  · rw [hb]
    exact le_top
  · let r : ℝ≥0 := (brownianLevelHittingTime X b ω).toNNReal
    have hr : X r ω=b := brownianLevelHittingTime_hit X b ω hc hb
    have hbetween : a ∈ uIcc (X 0 ω) (X r ω) := by
      rw [h0,hr]
      change min (0 : ℝ) b ≤ a ∧ a ≤ max (0 : ℝ) b
      rw [min_eq_left (ha.le.trans hab),max_eq_right (ha.le.trans hab)]
      exact ⟨ha.le,hab⟩
    obtain ⟨u,hu,hua⟩ := intermediate_value_uIcc hc.continuousOn hbetween
    have hu' : u ∈ Icc (0 : ℝ≥0) r := by simpa only [uIcc_of_le (show (0 : ℝ≥0) ≤ r from bot_le)] using hu
    calc
      brownianLevelHittingTime X a ω ≤ (u : ℝ≥0∞) := brownianLevelHittingTime_le_of_hit X a ω u hua
      _ ≤ (r : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hu'.2
      _ = brownianLevelHittingTime X b ω := ENNReal.coe_toNNReal hb

/-- Escape of all positive integer level times follows from boundedness on
compact intervals. The hit times themselves need not be finite. -/
lemma continuousLocal_level_times_escape {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, (T : ℝ≥0∞) ≤ brownianLevelHittingTime X ((n : ℝ)+1) ω := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hc).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt K
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra hbad
  have hh : brownianLevelHittingTime X ((n : ℝ)+1) ω < (T : ℝ≥0∞) := lt_of_not_ge hbad
  have hne : brownianLevelHittingTime X ((n : ℝ)+1) ω ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hh.le
  let u : ℝ≥0 := (brownianLevelHittingTime X ((n : ℝ)+1) ω).toNNReal
  have hu : u ≤ T := ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hne).trans_le hh.le)
  have hval : X u ω=(n : ℝ)+1 := brownianLevelHittingTime_hit X ((n : ℝ)+1) ω hc hne
  have hKu : X u ω ≤ K := hK ⟨u,⟨bot_le,hu⟩,rfl⟩
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

end
end ProSto.Martingales
