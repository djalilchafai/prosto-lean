import ProSto.Brownian.SourcePlanarBrownianRecurrence
import ProSto.Brownian.SourceBrownianHighDimensionTransience
import ProSto.Brownian.SourceArchivedLevelRecurrence

/-! The Brownian half of the dimensional recurrence/transience comparison.
A common random translation is allowed on the original probability space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem source_brownian_low_dimension_recurrence
    {d : ℕ} (hd : d=1 ∨ d=2) {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) :
    ∀ᵐ ω ∂P, ∀ U ∈ 𝓝 (B 0 ω), ∃ᶠ t : ℝ≥0 in atTop, B t ω ∈ U := by
  let C := sourceCenteredProcess B
  have hC := hB.center
  have h0 : ∀ᵐ ω ∂P, C 0 ω=0 := ae_of_all _ fun _ => sub_self _
  have hrec : ∀ᵐ ω ∂P, ∀ U ∈ 𝓝 (0 : Fin d → ℝ), ∃ᶠ t : ℝ≥0 in atTop, C t ω ∈ U := by
    rcases hd with rfl|rfl
    · have hscalar := hC.zeroStart_coordinate_isBrownianReal h0 0
      have hm := fun t => (measurable_pi_apply (0:Fin 1)).comp (hC.measurable t)
      filter_upwards [brownian_hits_every_level_after_cutoffs hscalar hm] with ω hw
      intro U hU
      apply frequently_atTop.mpr
      intro T
      obtain ⟨t,ht,hz⟩ := hw 0 T
      have he : C t ω=0 := by funext i; fin_cases i; exact hz
      exact ⟨t,ht.le,he ▸ mem_of_mem_nhds hU⟩
    · exact source_brownian_planar_neighborhood_recurrence hC h0
  filter_upwards [hrec] with ω hw
  intro U hU
  let f := fun z : Fin d → ℝ => z+B 0 ω
  have hcont : ContinuousAt f 0 := continuousAt_id.add continuousAt_const
  have hpre : f ⁻¹' U ∈ 𝓝 (0 : Fin d → ℝ) := hcont.preimage_mem_nhds (by simpa [f] using hU)
  exact (hw _ hpre).mono (fun t ht => by simpa [f,C,sourceCenteredProcess] using ht)

theorem source_brownian_any_start_compact_escape
    {d : ℕ} (hd : 3≤d) {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => ‖B t ω‖) atTop atTop ∧
      ∀ K : Set (Fin d → ℝ), IsCompact K → ∀ᶠ t : ℝ≥0 in atTop, B t ω ∉ K := by
  have h0 : ∀ᵐ ω ∂P, sourceCenteredProcess B 0 ω=0 := ae_of_all _ fun _ => sub_self _
  filter_upwards [source_brownian_transient_high_dimension hd hB.center h0] with ω hω
  have ht : Tendsto (fun t : ℝ≥0 => ‖B t ω‖) atTop atTop := by
    apply tendsto_atTop.mpr
    intro R
    filter_upwards [hω.1.eventually (eventually_ge_atTop (R+‖B 0 ω‖))] with t ht
    change R+‖B 0 ω‖ ≤ ‖B t ω-B 0 ω‖ at ht
    linarith only [ht,norm_sub_le (B t ω) (B 0 ω)]
  refine ⟨ht,fun K hK => ?_⟩
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  exact (ht.eventually (eventually_gt_atTop R)).mono fun t h htK => (not_le_of_gt h) (hR _ htK)

end ProSto.Brownian
