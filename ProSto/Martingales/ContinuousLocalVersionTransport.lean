import ProSto.Martingales.ContinuousLocalSourceDefinitions
import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation

/-! Version transport retains the required actual adaptation. In particular,
fixed-time AE equality is not used to assert equality of raw filtrations or
measurability of raw stopped values. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {M N A C : ℝ≥0 → Ω → ℝ}

/-- A genuinely adapted, everywhere continuous version inherits localization
from indistinguishability, even on an incomplete original space. -/
theorem continuousLocal_isLocal_of_indistinguishable
    (hM : IsSourceContinuousLocalMartingale F P M)
    (hn : StronglyAdapted F N) (hnc : ∀ ω, Continuous (fun t => N t ω))
    (he : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω) : IsSourceContinuousLocalMartingale F P N := by
  rcases hM with ⟨hm,hc,L,hL⟩
  refine ⟨hn,Eventually.of_forall hnc,L,?_⟩
  intro n
  have hadapt : StronglyAdapted F (fun t ω => N t ω-N 0 ω) :=
    fun t => (hn t).sub ((hn 0).mono (F.mono bot_le))
  have hcont (ω : Ω) : Continuous (fun t => N t ω-N 0 ω) := (hnc ω).sub continuous_const
  apply (hL n).congr (hadapt.stoppedProcess hcont (L.stopping n))
  intro t
  filter_upwards [he] with ω hω
  unfold stoppedProcess
  dsimp only
  rw [hω _,hω 0]

/-- Actual physical mesh sums and their target agree under simultaneous AE
path equality. New adaptation is supplied explicitly rather than inferred
from raw null modifications. -/
theorem continuousLocal_quadraticVariation_of_indistinguishable
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hc : StronglyAdapted F C)
    (heM : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω)
    (heA : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω) :
    IsSourceContinuousQuadraticVariation F P N C := by
  refine ⟨hc,?_,?_,?_,?_⟩
  · filter_upwards [hA.continuous_ae,heA] with ω hω he
    have hp : (fun t => A t ω)=(fun t => C t ω) := funext he
    rwa [← hp]
  · filter_upwards [hA.zero_ae,heA] with ω hω he
    rw [← he 0]
    exact hω
  · filter_upwards [hA.monotone_ae,heA] with ω hω he
    intro s t hst
    dsimp only
    rw [← he s,← he t]
    exact hω hst
  · intro T
    apply (hA.mesh_limit T).congr
    · intro δ
      filter_upwards [heM] with ω he
      unfold brownianPartitionQuadraticVariation
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only
      rw [he _,he _]
    · exact heA.mono (fun ω he => he T)

end
end ProSto.Martingales
