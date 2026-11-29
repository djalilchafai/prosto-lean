import ProSto.Brownian.ItoSourceLocalizingEnergyClock

/-! Actual bounded energy-level stopping times, monotone and divergent
on every path of the repaired continuous real clock. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def sourceItoEnergyLocalizer {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  min (brownianLevelHittingTime A ((n : ℝ)+1) ω) (((n : ℝ≥0)+1) : ℝ≥0∞)

lemma sourceItoEnergyLocalizer_isStoppingTime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (A : ℝ≥0 → Ω → ℝ) (hA : StronglyAdapted F A)
    (hC : ∀ ω, Continuous (fun t => A t ω)) (n : ℕ) :
    IsStoppingTime F (sourceItoEnergyLocalizer A n) :=
  (itoSource_levelHit_isStoppingTime_of_continuous F A (fun t => (hA t).measurable) hC _).min_const _

lemma sourceItoEnergyLocalizer_bound {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourceItoEnergyLocalizer A n ω ≤ (((n : ℝ≥0)+1) : ℝ≥0∞) := min_le_right _ _

lemma sourceItoEnergyLocalizer_energy_bound {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (hC : ∀ ω, Continuous (fun t => A t ω)) (hMono : ∀ ω, Monotone (fun t => A t ω))
    (h0 : ∀ ω, A 0 ω=0) (n : ℕ) (ω : Ω) :
    A (sourceItoEnergyLocalizer A n ω).toNNReal ω ≤ (n : ℝ)+1 :=
  itoSource_monotone_levelHit_cap_bound A ω (hC ω) (hMono ω) (h0 ω) (by positivity) _

lemma itoSource_continuous_positive_levelHit_mono {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (hC : Continuous (fun t => A t ω)) (h0 : A 0 ω=0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    brownianLevelHittingTime A a ω ≤ brownianLevelHittingTime A b ω := by
  by_cases hb : brownianLevelHittingTime A b ω=∞
  · rw [hb]; exact le_top
  let R := (brownianLevelHittingTime A b ω).toNNReal
  have hv : A R ω=b := brownianLevelHittingTime_hit A b ω hC hb
  have hh : brownianLevelHittingTime A a ω ≤ (R : ℝ≥0∞) := by
    rw [brownian_hit_le_iff_sup_of_zero A a ha.le ω R hC h0]
    exact (hab.trans_eq hv.symm).trans
      (le_csSup ((isCompact_Icc.image hC).bddAbove) ⟨R,⟨bot_le,le_rfl⟩,rfl⟩)
  exact hh.trans_eq (ENNReal.coe_toNNReal hb)

lemma sourceItoEnergyLocalizer_monotone {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (hC : ∀ ω, Continuous (fun t => A t ω)) (h0 : ∀ ω, A 0 ω=0) (ω : Ω) :
    Monotone (fun n : ℕ => sourceItoEnergyLocalizer A n ω) := by
  intro n m hnm
  apply min_le_min
  · exact itoSource_continuous_positive_levelHit_mono A ω (hC ω) (h0 ω)
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · exact_mod_cast Nat.add_le_add_right hnm 1

lemma sourceItoEnergyLocalizer_tendsto_top {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (hC : ∀ ω, Continuous (fun t => A t ω)) (hMono : ∀ ω, Monotone (fun t => A t ω))
    (ω : Ω) : Tendsto (fun n : ℕ => sourceItoEnergyLocalizer A n ω) atTop (𝓝 ∞) := by
  apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
  intro R
  obtain ⟨N,hN⟩ := exists_nat_gt (max (R : ℝ) (A R ω))
  apply eventually_atTop.mpr
  refine ⟨N,?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : (R : ℝ≥0∞) < (((n : ℝ≥0)+1) : ℝ≥0∞) := by
    have hr : (R : ℝ) < (n : ℝ)+1 := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le (by linarith)
    exact_mod_cast hr
  have hval : A R ω < (n : ℝ)+1 := (lt_of_le_of_lt (le_max_right _ _) hN).trans_le (by linarith)
  exact lt_min (itoSource_monotone_before_hit_of_value_lt A ω (hC ω) (hMono ω) R hval) hR

end
end ProSto.Brownian
