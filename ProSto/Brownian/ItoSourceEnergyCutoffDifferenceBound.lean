import ProSto.Brownian.ItoSourceProcessDifferenceQuadratic
import ProSto.Brownian.ItoSourceEnergyCutoffBound

/-! Exact raw input locality for energy cutoffs. Vanishing on a past
interval forces its derived progressive energy to vanish there; this is
proved from actual past dyadic samples, without a stopping or stochastic
output locality premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

lemma sourceItoProgressiveRepresentative_zero_of_zero_before
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) (T : ℝ≥0) (hH : ∀ t, t ≤ T → H t ω=0)
    {s : ℝ≥0} (hs : s ≤ T) : sourceItoProgressiveRepresentative H s ω=0 := by
  change limUnder atTop (fun n => H (brownianDyadicLower n s) ω)=0
  have he : (fun n => H (brownianDyadicLower n s) ω)=(fun _ : ℕ => (0 : ℝ)) :=
    funext (fun n => hH _ ((brownianDyadicLower_le n s).trans hs))
  rw [he]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).limUnder_eq

lemma sourceItoRealEnergy_zero_of_zero_before
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) (T : ℝ≥0) (hH : ∀ t, t ≤ T → H t ω=0) :
    sourceItoRealEnergy H T ω=0 := by
  unfold sourceItoRealEnergy sourceItoLocalEnergy
  have he : (fun r : ℝ => ENNReal.ofReal ((sourceItoProgressiveRepresentative H (Real.toNNReal r) ω)^2))
      =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))] fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [sourceItoProgressiveRepresentative_zero_of_zero_before H ω T hH (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
    simp
  rw [lintegral_congr_ae he,lintegral_zero,ENNReal.toReal_zero]

lemma sourceItoEnergyCutoff_difference_energy_zero_of_lt
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) (c d : ℝ≥0∞) (T : ℝ≥0)
    (hbound : sourceItoLocalEnergy H T ω < min c d) :
    sourceItoRealEnergy (sourceItoDifference (sourceItoEnergyCutoff H c) (sourceItoEnergyCutoff H d)) T ω=0 := by
  apply sourceItoRealEnergy_zero_of_zero_before
  intro t ht
  have he := (sourceItoLocalEnergy_monotone H ω ht).trans_lt hbound
  have hc : sourceItoLocalEnergy H t ω < c := he.trans_le (min_le_left _ _)
  have hd : sourceItoLocalEnergy H t ω < d := he.trans_le (min_le_right _ _)
  simp only [sourceItoDifference,sourceItoEnergyCutoff,ite_eq_left hc,ite_eq_left hd,sub_self]

lemma sourceItoEnergyCutoff_difference_energy_event_subset
    (H : ℝ≥0 → Ω → ℝ) (c d : ℝ≥0∞) (T : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    {ω | b ≤ sourceItoRealEnergy (sourceItoDifference (sourceItoEnergyCutoff H c) (sourceItoEnergyCutoff H d)) T ω} ⊆
      {ω | min c d ≤ sourceItoLocalEnergy H T ω} := by
  intro ω hω
  by_contra hn
  have he := sourceItoEnergyCutoff_difference_energy_zero_of_lt H ω c d T (lt_of_not_ge hn)
  change b ≤ sourceItoRealEnergy (sourceItoDifference (sourceItoEnergyCutoff H c) (sourceItoEnergyCutoff H d)) T ω at hω
  rw [he] at hω
  exact (not_le.mpr hb) hω

end
end ProSto.Brownian
