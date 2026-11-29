import ProSto.Martingales.CadlagJumpBracketContinuousModel

/-! Jump/noncoincidence component of the continuous-time bracket footnote.
The actual QV is derived on every strict physical partition. The predictable
clock is the original previous-time conditional-variance bracket embedded
at integer times. No BDG or predictable stochastic-integral claim is made. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem cadlagJumpProcess_eq_oneJump : cadlagJumpProcess=sourceCadlagOneJump cadlagJumpVariable := by
  funext t ω
  rw [cadlagJumpProcess_step]
  simp only [sourceCadlagOneJump,sourceCadlagUnitStep]
  split_ifs <;> simp

 theorem cadlagJumpRightClock_eq_oneJump_square :
    cadlagJumpRightClock=(fun t ω => sourceCadlagUnitStep t*(cadlagJumpVariable ω)^2) := by
  funext t ω
  rw [cadlagJumpRightClock_step]
  simp only [sourceCadlagUnitStep]
  split_ifs <;> simp

 theorem cadlagJump_partition_exact (T : ℝ≥0) (δ : IntervalPartition 0 (T : ℝ)) (ω : CadlagJumpSample) :
    brownianPartitionQuadraticVariation (fun r => cadlagJumpProcess r.toNNReal) δ ω=
      cadlagJumpRightClock T ω := by
  rw [cadlagJumpProcess_eq_oneJump,cadlagJumpRightClock_eq_oneJump_square]
  exact sourceCadlagOneJump_partition_exact _ _ _ _

 theorem cadlagJump_right_quadratic_variation :
    IsSourceCadlagRightQuadraticVariation cadlagJumpFiltration cadlagJumpProbability
      cadlagJumpProcess cadlagJumpRightClock where
  process_adapted := cadlagJumpProcess_martingale.stronglyAdapted
  process_cadlag_ae := Filter.Eventually.of_forall cadlagJumpProcess_cadlag
  clock_adapted := cadlagJumpRightClock_adapted
  clock_cadlag_ae := Filter.Eventually.of_forall cadlagJumpRightClock_cadlag
  zero_ae := by rw [cadlagJumpRightClock_zero]
  monotone_ae := Filter.Eventually.of_forall cadlagJumpRightClock_monotone
  mesh_limit := by
    intro T
    rw [cadlagJumpProcess_eq_oneJump,cadlagJumpRightClock_eq_oneJump_square]
    exact sourceCadlagOneJump_all_fine_mesh_limit _ _ _

 theorem cadlagJump_predictable_compensator :
    IsSourceCadlagPredictableCompensator cadlagJumpFiltration cadlagJumpProbability
      cadlagJumpProcess cadlagJumpPredictableClock where
  martingale := cadlagJumpProcess_martingale
  square_integrable := cadlagJumpProcess_memLp
  process_cadlag_ae := Filter.Eventually.of_forall cadlagJumpProcess_cadlag
  predictable := cadlagJumpPredictableClock_predictable
  clock_cadlag_ae := Filter.Eventually.of_forall cadlagJumpPredictableClock_cadlag
  zero_ae := by rw [cadlagJumpPredictableClock_zero]
  monotone_ae := Filter.Eventually.of_forall cadlagJumpPredictableClock_monotone
  compensated_square := cadlagJump_square_compensation_martingale

 theorem cadlagJump_clocks_disagree_probability (t : ℝ≥0) (ht : 1≤t) :
    cadlagJumpProbability {ω | cadlagJumpRightClock t ω≠cadlagJumpPredictableClock t ω}=1 := by
  have he : {ω | cadlagJumpRightClock t ω≠cadlagJumpPredictableClock t ω}=univ := by
    ext ω
    simp [cadlagJump_clocks_ne_after_jump t ht ω]
  rw [he,measure_univ]

 theorem cadlagJump_clocks_not_ae_equal (t : ℝ≥0) (ht : 1≤t) :
    ¬ cadlagJumpRightClock t =ᵐ[cadlagJumpProbability] cadlagJumpPredictableClock t := by
  intro h
  obtain ⟨ω,hω⟩ := h.exists
  exact cadlagJump_clocks_ne_after_jump t ht ω hω

 theorem cadlagJump_actual_left_limit (ω : CadlagJumpSample) :
    Tendsto (fun t => cadlagJumpProcess t ω) (𝓝[<] (1 : ℝ≥0)) (𝓝 (0 : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < 1 at ht
  simp [cadlagJumpProcess_step,not_le_of_gt ht]

 theorem cadlagJump_actual_jump (ω : CadlagJumpSample) : cadlagJumpProcess 1 ω≠0 := by
  rw [cadlagJumpProcess_step]
  fin_cases ω <;> norm_num [cadlagJumpVariable]

 theorem cadlagJump_discrete_embedding (n : ℕ) (ω : CadlagJumpSample) :
    cadlagJumpProcess n ω=cadlagJumpDiscreteProcess n ω :=
  congrFun (sourceDiscreteFloorProcess_at_nat _ _) ω

 theorem cadlagJump_right_clock_discrete_definition (t : ℝ≥0) (ω : CadlagJumpSample) :
    cadlagJumpRightClock t ω=sourceDiscreteRightBracket cadlagJumpDiscreteProcess
      (sourceDiscreteFloorIndex t) ω := rfl

 theorem cadlagJump_predictable_clock_discrete_definition (t : ℝ≥0) (ω : CadlagJumpSample) :
    cadlagJumpPredictableClock t ω=obliqueBracket cadlagJumpDiscreteFiltration cadlagJumpProbability
      cadlagJumpDiscreteProcess (sourceDiscreteFloorIndex t) ω := rfl

 /-- Genuine derived counterexample to equality of right and predictable
 brackets for all square-integrable càdlàg continuous-time martingales. -/
 theorem cadlagJump_brackets_source_counterexample :
    IsSourceCadlagRightQuadraticVariation cadlagJumpFiltration cadlagJumpProbability cadlagJumpProcess cadlagJumpRightClock ∧
    IsSourceCadlagPredictableCompensator cadlagJumpFiltration cadlagJumpProbability cadlagJumpProcess cadlagJumpPredictableClock ∧
    Martingale (fun t ω => cadlagJumpRightClock t ω-cadlagJumpPredictableClock t ω) cadlagJumpFiltration cadlagJumpProbability ∧
    (∀ t : ℝ≥0, 1≤t → ¬ cadlagJumpRightClock t =ᵐ[cadlagJumpProbability] cadlagJumpPredictableClock t) ∧
    (∀ ω, Tendsto (fun t => cadlagJumpProcess t ω) (𝓝[<] (1 : ℝ≥0)) (𝓝 (0 : ℝ)) ∧ cadlagJumpProcess 1 ω≠0) :=
  ⟨cadlagJump_right_quadratic_variation,cadlagJump_predictable_compensator,
   cadlagJump_right_compensation_martingale,cadlagJump_clocks_not_ae_equal,
   fun ω => ⟨cadlagJump_actual_left_limit ω,cadlagJump_actual_jump ω⟩⟩

end
end ProSto.Martingales
