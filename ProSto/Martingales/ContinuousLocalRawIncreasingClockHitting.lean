import ProSto.Brownian.BrownianLevelHittingTime
import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Actual level hits of raw continuous increasing adapted clocks are
stopping times in the original filtration. No completeness or right
continuity of the filtration is required, and level zero is retained. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_rawIncreasingHit_le_iff {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous (fun t => A t ω))
    (hm : Monotone (fun t => A t ω)) (h0 : A 0 ω=0)
    (a : ℝ) (ha : 0 ≤ a) (t : ℝ≥0) :
    brownianLevelHittingTime A a ω ≤ t ↔ a ≤ A t ω := by
  rw [brownianLevelHittingTime_le_iff A a ω t hc]
  constructor
  · rintro ⟨s,hst,hsa⟩
    exact hsa ▸ hm hst
  · intro hat
    obtain ⟨s,hs,hsa⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ t from bot_le)
      hc.continuousOn (show a ∈ Icc (A 0 ω) (A t ω) from ⟨h0 ▸ ha,hat⟩)
    exact ⟨s,hs.2,hsa⟩

 theorem continuousLocal_rawIncreasingHit_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (hc : ∀ ω, Continuous (fun t => A t ω)) (hm : ∀ ω, Monotone (fun t => A t ω))
    (h0 : ∀ ω, A 0 ω=0) (a : ℝ) (hapos : 0 ≤ a) :
    IsStoppingTime F (brownianLevelHittingTime A a) := by
  intro t
  have he : {ω | brownianLevelHittingTime A a ω ≤ t}={ω | a ≤ A t ω} := by
    ext ω
    exact continuousLocal_rawIncreasingHit_le_iff A ω (hc ω) (hm ω) (h0 ω) a hapos t
  change MeasurableSet[F t] {ω | brownianLevelHittingTime A a ω ≤ (t : ℝ≥0∞)}
  rw [he]
  exact measurableSet_le measurable_const (ha t).measurable

end
end ProSto.Martingales
