import ProSto.Martingales.ContinuousLocalCompleteRawQuadraticConstruction
import ProSto.Martingales.ContinuousLocalRawLocalLinearClosure
import ProSto.Martingales.ContinuousLocalNonnegativeZeroLocal
import ProSto.Martingales.ContinuousLocalIncreasingDifferenceQVZero

/-! Intrinsic clock uniqueness on the complete raw-continuous auxiliary
domain. The clock difference is a genuinely derived continuous-local
finite-variation process; its constructed actual QV is proved zero, and
nonnegative localization then forces its square to vanish. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_raw_intrinsic_unique {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (hF : BrownianCompleteFiltration P F) (M A C : ℝ≥0 → Ω → ℝ)
    (hA : IsSourceContinuousBracket F P M A) (hC : IsSourceContinuousBracket F P M C)
    (hm : ∀ ω, Continuous (fun t => M t ω))
    (ha : ∀ ω, Continuous (fun t => A t ω)) (hc : ∀ ω, Continuous (fun t => C t ω))
    (ha0 : ∀ ω, A 0 ω=0) (hc0 : ∀ ω, C 0 ω=0)
    (hma : ∀ ω, Monotone (fun t => A t ω)) (hmc : ∀ ω, Monotone (fun t => C t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, A t ω=C t ω := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω => A t ω-C t ω
  have hD : IsSourceContinuousLocalMartingale F P D := by
    have hh := continuousLocal_raw_sub_isLocal hC.compensated_local hA.compensated_local
      (fun ω => ((hm ω).sub continuous_const).pow 2 |>.sub (hc ω))
      (fun ω => ((hm ω).sub continuous_const).pow 2 |>.sub (ha ω))
    convert hh using 1
    funext t ω
    dsimp [D]
    ring
  have hdc (ω : Ω) : Continuous (fun t => D t ω) := (ha ω).sub (hc ω)
  have hd0 (ω : Ω) : D 0 ω=0 := by simp [D,ha0 ω,hc0 ω]
  obtain ⟨V,hVI,hVQ,hvc,hv0,hvm⟩ := continuousLocal_complete_raw_quadratic_clock_exists hF D hD hdc
  have hVzero := continuousLocal_increasingDifference_actualQV_zero A C V hD.1 ha hc hma hmc hVQ
  have hSquare : IsSourceContinuousLocalMartingale F P (fun t ω => (D t ω)^2) := by
    apply continuousLocal_isLocal_of_indistinguishable hVI.compensated_local
    · intro t
      exact (hD.1 t).pow 2
    · intro ω
      exact (hdc ω).pow 2
    · filter_upwards [hVzero] with ω hω
      intro t
      rw [hd0 ω,hω t]
      simp
  have hzero := continuousLocal_nonnegative_zero_start_is_zero hSquare
    (fun ω => by rw [hd0 ω];norm_num) (Eventually.of_forall (fun ω t => sq_nonneg (D t ω)))
  filter_upwards [hzero] with ω hω
  intro t
  have hd : D t ω=0 := sq_eq_zero_iff.mp (hω t)
  exact sub_eq_zero.mp hd

end
end ProSto.Martingales
