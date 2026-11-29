import ProSto.Markov.SourceErgodicEmpiricalMeasure
import ProSto.Markov.RecurrentReturnEpochStrongLaw

/-! Invariant-mass estimation by pooled excursions and by the original-path histogram. -/
open MeasureTheory Filter Set ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem pooled_excursion_invariant_mass_estimator (K : E → E → ℝ≥0∞) (rows : ∀ x,∑' y,K x y=1)
    (ir : ∀ x y,sourceKernelLeads K x y) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight K (fun x => μ {x})) (x : E) (m : ℕ) (hm : 0 < m)
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Fin m → Ω → ℕ → E)
    (meas : ∀ j,Measurable (W j)) (law : ∀ j, P.map (W j)=(canonicalSourceLawFrom K rows x).measure) :
    μ {x}=(canonicalMeanReturnTime K rows x)⁻¹ ∧
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ((∑ j : Fin m, (singletonReturnNat x n (W j ω):ℝ)/n)/(m:ℝ))⁻¹)
      atTop (𝓝 (μ {x}).toReal) := by
  have h := irreducible_invariantProbability_positiveRecurrent K rows _ inv (probabilityMeasure_atom_sum μ inferInstance) ir
  let M := (canonicalMeanReturnTime K rows x).toReal
  have hp : M ≠ 0 := (ENNReal.toReal_pos (one_pos.trans_le (one_le_canonicalMeanReturnTime K rows x)).ne' (h.2 x).1.ne).ne'
  have limit := canonical_recurrent_returnEpoch_strongLaw_finiteMean K rows x
    ((sourceStateRecurrent_iff_actual_return K rows x).mpr (h.1 x)) (h.2 x).1
  have path (j : Fin m) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (singletonReturnNat x n (W j ω):ℝ)/n) atTop (𝓝 M) := by
    rw [←law j] at limit
    exact ae_of_ae_map (meas j).aemeasurable limit
  refine ⟨(h.2 x).2,?_⟩
  filter_upwards [ae_all_iff.mpr path] with ω hω
  have avg := (tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => hω j).div_const (m:ℝ)
  have ne : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have val : (∑ _ : Fin m, M)/(m:ℝ)=M := by simp [ne]
  rw [val] at avg
  have := avg.inv₀ hp
  simpa only [(h.2 x).2,ENNReal.toReal_inv,M] using this

theorem empirical_histogram_invariant_mass (S : SourceMarkovProcess Ω E) (ir : ∀ a b,sourceKernelLeads S.transition a b)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight S.transition (fun x => μ {x})) :
    ∀ᵐ ω ∂S.measure, (∀ x : E, Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, if S.trajectory ω k=x then (1:ℝ) else 0)/n) atTop (𝓝 (μ {x}).toReal)) ∧
    Tendsto (fun n => sourceTotalVariation (pathEmpiricalMeasure (S.trajectory ω) n) μ) atTop (𝓝 0) := by
  have h (x : E) := ((ergodic_time_space_identity S ir μ inv (fun _ => 0) (by simp)).2.2.2 x).2.2
  filter_upwards [ae_all_iff.mpr h] with ω hω
  have freq (x : E) : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, if S.trajectory ω k=x then (1:ℝ) else 0)/n) atTop (𝓝 (μ {x}).toReal) := by
    simpa [singletonVisitCount,Nat.cast_ite] using hω x
  refine ⟨freq, (sourceTotalVariation_convergence_three μ _).2.mp ?_⟩
  intro x
  apply (freq x).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := (ergodic_empirical_measure_integral (S.trajectory ω) n hn (({x}:Set E).indicator (fun _ => (1:ℝ)))).2
  rw [integral_indicator (measurableSet_singleton x)] at he
  simpa [pathRewardSum,indicator_apply,measureReal_def] using he.symm

end ProSto.Markov
