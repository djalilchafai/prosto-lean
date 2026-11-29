import ProSto.Markov.UniformPointHitGeometricTail
import ProSto.Markov.SourceMarkovInitialEventMixture
import ProSto.Markov.IndependentMeetingTotalVariationBound

/-! The printed point-hitting bound controls the actual diagonal meeting
time of genuinely independent copies, with arbitrary original initial laws. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E Ω Ω' : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E] [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem sourceMarkov_uniformPoint_tail_bound (S : SourceMarkovProcess Ω E)
    (z : E) (δ : ℝ≥0∞) (hδ : ∀ x,δ≤S.transition x z) (n : ℕ) :
    S.measure {ω | (n : WithTop ℕ)<sourcePathFirstHit {z} (S.trajectory ω)}≤(1-δ)^n := by
  let C := {η : ℕ → E | (n : WithTop ℕ)<sourcePathFirstHit {z} η}
  have he : C=pathAvoidSet n {z} := by
    ext η
    change ((n : WithTop ℕ)<sourcePathFirstHit {z} η) ↔ _
    rw [sourcePathFirstHit_survival]
    rfl
  have hC : MeasurableSet C := by rw [he]; exact measurableSet_pathAvoidSet n (measurableSet_singleton z)
  change S.measure (S.trajectory ⁻¹' C)≤_
  rw [sourceMarkov_initial_event_mixture S z C hC]
  calc
    (∑' x,S.initialLaw x*(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C)≤
        ∑' x,S.initialLaw x*(1-δ)^n := by
      apply ENNReal.tsum_le_tsum
      intro x
      exact mul_le_mul' le_rfl (uniformPointHit_canonical_tail_bound S.transition S.transition_row_sum z δ hδ n x)
    _ = (1-δ)^n := by rw [ENNReal.tsum_mul_right,S.initialLaw_sum,one_mul]

theorem independentMeeting_geometric_tail_bound (S : SourceMarkovProcess Ω E)
    (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (z : E) (ε : ℝ≥0∞) (hε : ∀ x y,ε≤S.transition x y) (n : ℕ) :
    (S.measure.prod R.measure) {ω | (n : WithTop ℕ)< independentMeetingTime S R ω}≤(1-ε^2)^n := by
  let P := independentProductSourceProcess S R hK
  have hp : ∀ a,ε^2≤P.transition a (z,z) := by
    intro a
    change ε^2≤S.transition a.1 z*S.transition a.2 z
    simpa only [pow_two] using mul_le_mul' (hε a.1 z) (hε a.2 z)
  have hh := sourceMarkov_uniformPoint_tail_bound P (z,z) (ε^2) hp n
  apply le_trans (measure_mono ?_) hh
  intro ω hω
  change (n : WithTop ℕ)<sourcePathFirstHit {(z,z)} (independentProductTrajectory S R ω)
  rw [sourcePathFirstHit_survival]
  change (n : WithTop ℕ)<sourcePathFirstHit couplingDiagonal (independentProductTrajectory S R ω) at hω
  rw [sourcePathFirstHit_survival] at hω
  rintro ⟨j,hj,hpoint⟩
  apply hω
  refine ⟨j,hj,?_⟩
  rw [Set.mem_singleton_iff] at hpoint
  rw [hpoint]
  rfl

end ProSto.Markov
