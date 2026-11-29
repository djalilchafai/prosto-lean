import ProSto.Brownian.ItoSourceLocalEnergyContinuity

/-! Actual energy cutoffs preserve the source adapted càdlàg domain.
The clock is the derived original-filtration process, not a supplied
stopping/energy contract. Finite expected cutoff energy is separate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_continuous_monotone_threshold_cadlag
    (A : ℝ≥0 → ℝ≥0∞) (hA : Continuous A) (hmono : Monotone A) (c : ℝ≥0∞) :
    IsCadlag (fun t => if A t < c then (1 : ℝ) else 0) := by
  constructor
  · intro t
    by_cases ht : A t < c
    · have he : ∀ᶠ s in 𝓝[Ioi t] t, (1 : ℝ)=(if A s < c then 1 else 0) := by
        filter_upwards [(hA.continuousAt.tendsto.eventually (eventually_lt_nhds ht)).filter_mono nhdsWithin_le_nhds]
          with s hs
        simp only [ite_eq_left hs]
      change Tendsto (fun s => if A s < c then (1 : ℝ) else 0) _ _
      simpa only [ite_eq_left ht] using tendsto_const_nhds.congr' he
    · have he : ∀ᶠ s in 𝓝[Ioi t] t, (0 : ℝ)=(if A s < c then 1 else 0) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [ite_eq_right (fun h => ht ((hmono hs.le).trans_lt h))]
      change Tendsto (fun s => if A s < c then (1 : ℝ) else 0) _ _
      simpa only [ite_eq_right ht] using tendsto_const_nhds.congr' he
  · intro t
    by_cases hx : ∃ s : ℝ≥0, s < t ∧ c ≤ A s
    · obtain ⟨s,hst,hs⟩ := hx
      refine ⟨0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds] with u hu
      exact (ite_eq_right (not_lt.mpr (hs.trans (hmono hu.le)))).symm
    · refine ⟨1,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have ha : A s < c := lt_of_not_ge (fun h => hx ⟨s,hs,h⟩)
      exact (ite_eq_left ha).symm

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def sourceItoEnergyCutoff (H : ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if sourceItoLocalEnergy H t ω < c then H t ω else 0

lemma sourceItoEnergyCutoff_adapted (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (c : ℝ≥0∞) :
    Adapted F (sourceItoEnergyCutoff H c) := by
  intro t
  have he := sourceItoLocalEnergy_adapted F H hH t
  change Measurable[F t] (fun ω => if sourceItoLocalEnergy H t ω < c then H t ω else 0)
  exact (hH t).ite (measurableSet_lt he measurable_const) measurable_const

lemma sourceItoEnergyCutoff_cadlag_ae (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (c : ℝ≥0∞) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => sourceItoEnergyCutoff H c t ω) := by
  filter_upwards [hc,sourceItoLocalEnergy_continuous_ae P H hc] with ω hω hA
  have hi := itoSource_continuous_monotone_threshold_cadlag (fun t => sourceItoLocalEnergy H t ω)
    hA (sourceItoLocalEnergy_monotone H ω) c
  have hh := hω.mul hi
  convert hh using 1
  funext t
  change (if sourceItoLocalEnergy H t ω < c then H t ω else 0) =
    H t ω*(if sourceItoLocalEnergy H t ω < c then 1 else 0)
  split_ifs <;> simp

lemma sourceItoEnergyCutoff_zero_threshold (H : ℝ≥0 → Ω → ℝ) :
    sourceItoEnergyCutoff H 0=(fun _ _ => (0 : ℝ)) := by
  funext t ω
  simp [sourceItoEnergyCutoff]

lemma sourceItoEnergyCutoff_initial (H : ℝ≥0 → Ω → ℝ) {c : ℝ≥0∞} (hc : 0 < c) (ω : Ω) :
    sourceItoEnergyCutoff H c 0 ω=H 0 ω := by
  simp only [sourceItoEnergyCutoff,sourceItoLocalEnergy_zero,ite_eq_left hc]

end
end ProSto.Brownian
