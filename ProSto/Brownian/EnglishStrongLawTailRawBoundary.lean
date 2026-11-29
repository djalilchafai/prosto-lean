import ProSto.Brownian.BrownianRawNondegenerateBoundary
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import ProSto.Brownian.MBSLLNDyadicRationalPathwiseLimit

/-! A Brownian path can have a nonmeasurable raw strong-law event when
continuity is only almost sure. The counterexample inserts recurrent diagonal
spikes on a null component of an actual Wiener space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

private def recurringSpike (H : Set ℝ≥0) (t x : ℝ≥0) : Fin 1 → ℝ := by
  classical
  exact fun _ => if x ∈ H ∧ ∃ k : ℕ, t = x+k then (t:ℝ) else 0

private theorem recurringSpike_measurable (H : Set ℝ≥0) (t : ℝ≥0) : Measurable (recurringSpike H t) := by
  let A := {x : ℝ≥0 | x ∈ H ∧ ∃ k : ℕ, t = x+k}
  have hA : A.Countable := (countable_range (fun k : ℕ => t-k)).mono fun x hx => by
    obtain ⟨k,hk⟩ := hx.2
    exact ⟨k,by simp [hk]⟩
  exact Measurable.of_eval (fun i => Measurable.ite hA.measurableSet measurable_const measurable_const)

private theorem recurringSpike_ratio_iff (H : Set ℝ≥0) (x : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 => recurringSpike H t x 0 / (t:ℝ)) atTop (𝓝 0) ↔ x ∉ H := by
  constructor
  · intro h hx
    let u := fun n : ℕ => x+(n:ℝ≥0)
    have hu : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => le_add_self) tendsto_natCast_atTop_atTop
    have hone : Tendsto (fun n : ℕ => recurringSpike H (u n) x 0 / (u n:ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      have hp : 0 < (u k : ℝ) := by dsimp [u]; positivity
      simp [recurringSpike,hx,show ∃ j : ℕ, u k = x+j from ⟨k,rfl⟩,hp.ne']
    exact zero_ne_one (tendsto_nhds_unique (h.comp hu) hone)
  · intro hx
    simp [recurringSpike,hx]

theorem english_strong_law_raw_event_nonmeasurable :
    ∃ B : ℝ≥0 → RawNondegenerateBoundary.Sample → Fin 1 → ℝ,
      IsSourceFilteredBrownian 1 RawNondegenerateBoundary.P RawNondegenerateBoundary.F B ∧
      (∀ᵐ ω ∂ RawNondegenerateBoundary.P, Tendsto (fun t : ℝ≥0 => B t ω 0 / (t:ℝ)) atTop (𝓝 0)) ∧
      ¬MeasurableSet {ω | Tendsto (fun t : ℝ≥0 => B t ω 0 / (t:ℝ)) atTop (𝓝 0)} := by
  obtain ⟨H,hH⟩ := RawStoppingBoundary.exists_nonmeasurable_nnreal
  let B := brownianNullComponentProcess (sourceWienerEvaluation 1) (recurringSpike H)
  have hB : IsSourceFilteredBrownian 1 RawNondegenerateBoundary.P RawNondegenerateBoundary.F B :=
    brownianNullComponent_isBrownian (sourceWienerMeasure 1) (sourceWienerFiltration 1)
      (sourceWienerEvaluation 1) (sourceWiener_canonical_Brownian 1)
      (fun w => w.continuous) _ (recurringSpike_measurable H)
  have hX := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae 0
  refine ⟨B,hB,ae_brownian_ratio_tendsto_zero_of_rational_block_bounds hX,?_⟩
  intro hm
  have h := hm.preimage (measurable_inr : Measurable (Sum.inr : ℝ≥0 → RawNondegenerateBoundary.Sample))
  have he : Sum.inr ⁻¹' {ω | Tendsto (fun t : ℝ≥0 => B t ω 0 / (t:ℝ)) atTop (𝓝 0)} = Hᶜ := by
    ext x
    exact recurringSpike_ratio_iff H x
  have hmH : MeasurableSet Hᶜ := he ▸ h
  exact hH (by simpa only [compl_compl] using hmH.compl)

end ProSto.Brownian
