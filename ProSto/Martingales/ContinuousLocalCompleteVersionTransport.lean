import ProSto.Martingales.ContinuousLocalVersionTransport
import ProSto.Brownian.BrownianCompletedPathSupremum

/-! Under the explicit null-complete filtration convention, simultaneous AE
path equality transfers localization to an actually adapted AE-continuous
process. The completeness input is retained: this does not infer raw stopped
measurability or a raw filtration identity on an incomplete original space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_stronglyMeasurable_of_ae {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (hF : BrownianCompleteFiltration P F) (t : ℝ≥0) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[F t] f) (he : f =ᵐ[P] g) :
    StronglyMeasurable[F t] g := by
  have hpre (U : Set ℝ) (hU : IsOpen U) : MeasurableSet[F t] (g ⁻¹' U) := by
    apply brownian_completed_event_of_ae P F hF t (hf.measurable hU.measurableSet)
    exact he.mono (fun ω hω => by simp only [Set.mem_preimage,hω])
  letI : MeasurableSpace Ω := F t
  exact (measurable_of_isOpen hpre).stronglyMeasurable

 theorem continuousLocal_complete_isLocal_of_indistinguishable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {M N : ℝ≥0 → Ω → ℝ} (hF : BrownianCompleteFiltration P F)
    (hM : IsSourceContinuousLocalMartingale F P M) (hn : StronglyAdapted F N)
    (hnc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (he : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω) :
    IsSourceContinuousLocalMartingale F P N := by
  rcases hM with ⟨hm,hmc,L,hL⟩
  refine ⟨hn,hnc,L,?_⟩
  intro n
  have hs (t : ℝ≥0) : stoppedProcess (fun s ω => M s ω-M 0 ω) (L.time n) t =ᵐ[P]
      stoppedProcess (fun s ω => N s ω-N 0 ω) (L.time n) t := by
    filter_upwards [he] with ω hω
    unfold stoppedProcess
    dsimp only
    rw [hω _,hω 0]
  exact (hL n).congr
    (fun t => continuousLocal_complete_stronglyMeasurable_of_ae hF t
      ((hL n).stronglyMeasurable t) (hs t)) hs

end
end ProSto.Martingales
