import ProSto.Brownian.BmdmSourceIncrementMoments

/-! The source hypotheses allow an arbitrary F0-measurable random initial
value; adding it preserves the Brownian increment conditions exactly. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownian_random_start {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownian d P F B) (A : Ω → Fin d → ℝ) (hA : Measurable[F 0] A) :
    IsSourceFilteredBrownianFromStart d P F (fun t ω => B t ω+A ω) := by
  have he (s t : ℝ≥0) : (fun ω => (B t ω+A ω)-(B s ω+A ω)) =
      (fun ω => B t ω-B s ω) := by
    funext ω
    abel
  constructor
  · intro t
    exact (hB.adapted t).add (hA.mono (F.mono bot_le) le_rfl)
  · filter_upwards [hB.continuous_ae] with ω hω
    exact hω.add continuous_const
  · intro s t hst
    rw [he]
    exact hB.increment_law s t hst
  · intro s t hst
    rw [he]
    exact hB.increment_indep s t hst

end ProSto.Brownian
