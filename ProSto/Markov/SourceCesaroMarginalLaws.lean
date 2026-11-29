import ProSto.Markov.SourceErgodicEmpiricalMeasure
import ProSto.Markov.SourceMatrixExpectation

/-! Cesàro means of the actual iterated transition laws, under arbitrary initialization. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def sourceCesaroLaw (S : SourceMarkovProcess Ω E) (n : ℕ) : Measure E :=
  let ν := S.measure.map (fun ω => S.trajectory ω 0)
  if n = 0 then ν else (n : ℝ≥0∞)⁻¹ •
    ∑ k ∈ Finset.range n, sourceKernelLawMeasure S.transition ν k

instance (S : SourceMarkovProcess Ω E) (n : ℕ) : IsProbabilityMeasure (sourceCesaroLaw S n) := by
  letI := S.probability
  let ν := S.measure.map (fun ω => S.trajectory ω 0)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (sourceMarkovProcess_coordinate_measurable S 0).aemeasurable).mpr inferInstance
  have (k : ℕ) : IsProbabilityMeasure (sourceKernelLawMeasure S.transition ν k) :=
    sourceKernelLawMeasure_probability _ S.transition_row_sum ν inferInstance k
  change IsProbabilityMeasure (if n = 0 then ν else _)
  split_ifs with hn
  · infer_instance
  · exact ⟨by simp [Measure.finsetSum_apply,ENNReal.inv_mul_cancel, Nat.cast_ne_zero.mpr hn]⟩

theorem source_cesaro_marginal_bounded_tests (S : SourceMarkovProcess Ω E)
    (hi : ∀ a b, sourceKernelLeads S.transition a b)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : InvariantENNWeight S.transition (fun z => μ {z}))
    (f : E → ℝ) (C : ℝ) (hf : ∀ x, |f x| ≤ C) :
    (∀ n : ℕ, 0 < n → (∫ z, f z ∂sourceCesaroLaw S n) =
      (∑ k ∈ Finset.range n, ∫ ω, f (S.trajectory ω k) ∂S.measure) / n) ∧
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ∫ ω, f (S.trajectory ω k) ∂S.measure) / n)
      atTop (𝓝 (∫ z, f z ∂μ)) := by
  letI := S.probability
  have hm := measurable_of_countable f
  have fi (ν : Measure E) [IsProbabilityMeasure ν] : Integrable f ν :=
    (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by simpa using hf z)
  have mi (k : ℕ) := sourceMarkovProcess_coordinate_measurable S k
  have (k : ℕ) : IsProbabilityMeasure (S.measure.map (fun ω => S.trajectory ω k)) :=
    (Measure.isProbabilityMeasure_map_iff (mi k).aemeasurable).mpr inferInstance
  have xi (k : ℕ) : Integrable (fun ω => f (S.trajectory ω k)) S.measure :=
    (fi _).comp_measurable (mi k)
  let avg := fun n : ℕ => fun ω => pathRewardSum f n (S.trajectory ω) / n
  have eq (n : ℕ) : (∫ ω, avg n ω ∂S.measure) =
      (∑ k ∈ Finset.range n, ∫ ω, f (S.trajectory ω k) ∂S.measure) / n := by
    simp [avg,pathRewardSum,integral_div, integral_finsetSum _ (fun i _ => xi i)]
  constructor
  · intro n hn
    simp only [sourceCesaroLaw,ite_eq_right hn.ne',integral_smul_measure,
      ← sourceMarkov_timeLaw_eq_initialAction]
    rw [integral_finsetSum_measure (fun i _ => fi (S.measure.map (fun ω => S.trajectory ω i)))]
    simp [integral_map (mi _).aemeasurable hm.aestronglyMeasurable, div_eq_inv_mul]
  · have hpos := irreducible_invariantProbability_positiveRecurrent S.transition S.transition_row_sum
      (fun z => μ {z}) hμ (probabilityMeasure_atom_sum _ inferInstance) hi
    have recs (x : E) := (sourceStateRecurrent_iff_actual_return _ _ x).mpr (hpos.1 x)
    have lim := (sourceMarkov_probability_invariant_time_strongLaw S hi recs μ inferInstance hμ f (fi μ)).1
    have bound (n : ℕ) (ω : Ω) : ‖avg n ω‖ ≤ C := by
      have cc : 0 ≤ C := (abs_nonneg (f (S.trajectory ω 0))).trans (hf _)
      by_cases hz : n = 0
      · simpa [hz,avg] using cc
      have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
      dsimp only [avg]
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
      unfold pathRewardSum
      calc |∑ k ∈ Finset.range n, f (S.trajectory ω k)| ≤ ∑ k ∈ Finset.range n, |f (S.trajectory ω k)| :=
             Finset.abs_sum_le_sum_abs _ _
           _ ≤ ∑ _k ∈ Finset.range n, C := Finset.sum_le_sum (fun _ _ => hf _)
           _ = _ := by simp [mul_comm]
    have conv := tendsto_integral_of_dominated_convergence (μ:=S.measure) (fun _ : Ω => C)
      (F:=avg) (fun n => ((Finset.measurable_fun_sum (Finset.range n)
        (fun k _ => hm.comp (mi k))).div_const (n:ℝ)).aestronglyMeasurable)
      (integrable_const C) (fun n => ae_of_all _ (bound n)) lim
    simpa [eq,integral_const,measureReal_def] using conv

theorem source_cesaro_marginal_weak [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]
    (S : SourceMarkovProcess Ω E) (hi : ∀ a b, sourceKernelLeads S.transition a b)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : InvariantENNWeight S.transition (fun z => μ {z})) :
    Tendsto (fun n => (sourceCesaroLaw S n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) := by
  apply (ProSto.Appendices.sourceTotalVariation_convergence_weak μ _).mp
  intro f ⟨C,hf⟩
  obtain ⟨he,hl⟩ := source_cesaro_marginal_bounded_tests S hi μ hμ f C hf
  exact hl.congr' ((eventually_gt_atTop 0).mono (fun n hn => (he n hn).symm))

end ProSto.Markov
