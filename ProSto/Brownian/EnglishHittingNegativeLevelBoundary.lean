import ProSto.Brownian.EnglishHittingContinuousMeasurability
import ProSto.Brownian.WienerSourceCanonicalBrownian
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! D12 negative levels: even on actual everywhere-continuous Brownian paths,
the upper supremum does not characterize a negative hit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

private theorem probability_one_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω} (h : ∀ᵐ ω ∂P, ω∈S) : P S=1 := by
  have he : S=ᵐ[P] Set.univ := by
    filter_upwards [h] with ω hω
    simp [hω]
  rw [measure_congr he,measure_univ]

private theorem positive_horizon_with_hit_probability_lt_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun s => B s ω)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    ∃ t : ℝ≥0, 0<t ∧ P {ω | brownianLevelHittingTime B (-1) ω≤t}<1 := by
  let T := brownianLevelHittingTime B (-1)
  have hT := source_levelHit_measurable_of_continuous B hm hc (-1)
  have hpos : ∀ᵐ ω ∂P, 0<T ω := by
    filter_upwards [h0] with ω hz
    apply lt_of_not_ge
    intro hh
    have hh' : brownianLevelHittingTime B (-1) ω≤(0 : ℝ≥0) := hh
    obtain ⟨s,hs,he⟩ := (brownianLevelHittingTime_le_iff B (-1) ω 0 (hc ω)).mp hh'
    have hs0 : s=0 := le_antisymm hs zero_le
    rw [hs0,hz] at he
    norm_num at he
  let u := fun n : ℕ => (1 : ℝ≥0)/((n : ℝ≥0)+1)
  have hu : ∀ᵐ ω ∂P, ω∈⋃ n : ℕ, {ω | (u n : ℝ≥0∞)<T ω} := by
    filter_upwards [hpos] with ω hω
    obtain ⟨r,hr0,hrT⟩ := exists_between hω
    have hrne : r≠∞ := ne_top_of_lt hrT
    have hrpos : 0<r.toNNReal := by
      rw [← ENNReal.coe_pos,ENNReal.coe_toNNReal hrne]
      exact hr0
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hrpos
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    exact (ENNReal.coe_lt_coe.mpr hn).trans (by simpa only [ENNReal.coe_toNNReal hrne] using hrT)
  have hmu : P (⋃ n : ℕ, {ω | (u n : ℝ≥0∞)<T ω})=1 := probability_one_of_ae hu
  have hex : ∃ n : ℕ, 0<P {ω | (u n : ℝ≥0∞)<T ω} := by
    by_contra! hh
    have hn (n : ℕ) : P {ω | (u n : ℝ≥0∞)<T ω}=0 := le_antisymm (hh n) zero_le
    have hz := measure_iUnion_null hn
    rw [hz] at hmu
    exact zero_ne_one hmu
  obtain ⟨n,hn⟩ := hex
  refine ⟨u n,by dsimp [u];positivity,?_⟩
  have hs : MeasurableSet {ω | T ω≤(u n : ℝ≥0∞)} := measurableSet_le hT measurable_const
  have he : {ω | T ω≤(u n : ℝ≥0∞)}ᶜ={ω | (u n : ℝ≥0∞)<T ω} := by ext ω;simp
  have hne : P {ω | T ω≤(u n : ℝ≥0∞)}≠1 := by
    intro h
    have hc0 : P {ω | (u n : ℝ≥0∞)<T ω}=0 := by
      rw [← he,prob_compl_eq_one_sub hs,h,tsub_self]
    rw [hc0] at hn
    exact (lt_irrefl _ hn)
  exact lt_of_le_of_ne prob_le_one hne

namespace EnglishNegativeHit
abbrev Sample := SourceWienerPath 1
abbrev P := sourceWienerMeasure 1
def B (t : ℝ≥0) (ω : Sample) : ℝ := sourceWienerEvaluation 1 t ω 0

theorem actual_source_isFrench :
    IsFrenchSourceBrownian 1 P (sourceWienerEvaluation 1) :=
  (sourceWiener_canonical_Brownian 1).isFrenchSourceBrownian

theorem original_zero_start : ∀ᵐ ω ∂P, B 0 ω=0 :=
  (sourceWienerEvaluation_zero_ae 1).mono (fun ω h => congrFun h 0)

theorem original_events_measurable (a : ℝ) (t : ℝ≥0) :
    MeasurableSet {ω | brownianLevelHittingTime B a ω≤t} ∧
      MeasurableSet {ω | a≤ sourceRationalPathSup B t ω} := by
  have hm (s : ℝ≥0) : Measurable (B s) :=
    (measurable_pi_apply 0).comp (sourceWienerEvaluation_measurable 1 s)
  have hc (ω : Sample) : Continuous (fun s => B s ω) := (continuous_apply 0).comp ω.continuous
  have hsup : Measurable (sourceRationalPathSup B t) := by
    have he : sourceRationalPathSup B t=pathSupremum (B := B) t :=
      funext (fun ω => sourceRationalPathSup_eq B t ω (hc ω))
    rw [he]
    exact source_pathSupremum_measurable_of_continuous B hm hc t
  exact ⟨measurableSet_le (source_levelHit_measurable_of_continuous B hm hc a) measurable_const,
    measurableSet_le measurable_const hsup⟩

theorem negative_level_sup_probability_counterexample : ∃ t : ℝ≥0, 0<t ∧
    P {ω | brownianLevelHittingTime B (-1) ω≤t}<1 ∧
    P {ω | (-1 : ℝ)≤ sourceRationalPathSup B t ω}=1 := by
  have hm (t : ℝ≥0) : Measurable (B t) :=
    (measurable_pi_apply 0).comp (sourceWienerEvaluation_measurable 1 t)
  have hc (ω : Sample) : Continuous (fun t => B t ω) := (continuous_apply 0).comp ω.continuous
  have hz : ∀ᵐ ω ∂P, B 0 ω=0 := (sourceWienerEvaluation_zero_ae 1).mono (fun ω h => congrFun h 0)
  obtain ⟨t,ht,hprob⟩ := positive_horizon_with_hit_probability_lt_one P B hm hc hz
  refine ⟨t,ht,hprob,probability_one_of_ae ?_⟩
  filter_upwards [hz] with ω hω
  have hb := ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).image (hc ω)).bddAbove
  have hle : 0≤ sourceRationalPathSup B t ω := by
    rw [sourceRationalPathSup_eq B t ω (hc ω)]
    exact le_csSup hb ⟨0,⟨le_rfl,zero_le⟩,hω⟩
  exact (by norm_num : (-1 : ℝ)≤0).trans hle
end EnglishNegativeHit
end ProSto.Brownian
