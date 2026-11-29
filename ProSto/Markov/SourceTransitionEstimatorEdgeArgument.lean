import ProSto.Markov.EstimPFullSourceTheorem

/-! The original adjacent-edge process, its invariant probability and the
two empirical averages in the transition estimator proof. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem estimator_original_edge_process (S : SourceMarkovProcess Ω E) :
    ∃ Z : SourceMarkovProcess Ω (PositiveEdge S.transition), Z.measure = S.measure ∧
      (∀ᵐ ω ∂S.measure, ∀ n, (Z.trajectory ω n).val=(S.trajectory ω n,S.trajectory ω (n+1))) ∧
      ∀ a b, Z.transition a b = if a.val.2=b.val.1 then S.transition b.val.1 b.val.2 else 0 := by
  let := S.probability
  obtain ⟨ω,hω⟩ := (sourceMarkovProcess_estimP_positive_edges_ae S).exists
  let a : PositiveEdge S.transition := ⟨(S.trajectory ω 0,S.trajectory ω 1),hω 0⟩
  exact ⟨sourceMarkov_positiveEdgeProcess S a,rfl,positiveEdgeTrajectory_eq_actual_ae S a,fun _ _ => rfl⟩

theorem estimator_edge_invariant_and_recurrent (S : SourceMarkovProcess Ω E)
    (ir : ∀ x y, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n x y)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight S.transition (fun x => μ {x})) :
    let K := S.transition
    let Q := positiveEdgeKernel K
    let M := positiveEdgeProbabilityMeasure K (fun x => μ {x})
    (∀ a b, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower Q n a b) ∧
      (∀ a : PositiveEdge K, M {a} = μ {a.val.1} * K a.val.1 a.val.2) ∧
      IsProbabilityMeasure M ∧ InvariantENNWeight Q (fun a => M {a}) ∧
      CanonicalKernelRecurrent Q (positiveEdgeKernel_row_sum K S.transition_row_sum) ∧
      ∀ a, canonicalMeanReturnTime Q (positiveEdgeKernel_row_sum K S.transition_row_sum) a<⊤ := by
  intro K Q M
  have mass := probabilityMeasure_atom_sum μ inferInstance
  exact ⟨positiveEdgeKernel_irreducible K ir,positiveEdgeProbabilityMeasure_singleton K _,
    positiveEdgeProbabilityMeasure_probability K S.transition_row_sum _ mass,positiveEdgeProbabilityMeasure_invariant K _ inv,
    positiveEdgeKernel_positiveRecurrent K S.transition_row_sum ir _ inv mass⟩

theorem estimator_edge_and_state_strong_laws (S : SourceMarkovProcess Ω E)
    (ir : ∀ x y, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n x y)
    (hp : ∀ x,canonicalMeanReturnTime S.transition S.transition_row_sum x<⊤)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight S.transition (fun x => μ {x})) :
    ∀ᵐ ω ∂S.measure, ∀ x y, let η := S.trajectory ω
      let p := (S.transition x y).toReal
      let m := (μ {x}).toReal
      (Tendsto (fun n => (singletonVisitCount x η n : ℝ)/(n:ℝ)) atTop (𝓝 m)) ∧
      (0<S.transition x y → Tendsto (fun n => pathTransitionPairCount x y η n/(n:ℝ)) atTop (𝓝 (m*p)) ∧
        Tendsto (transitionKernelEstimator x y η) atTop (𝓝 ((m*p)/m)) ∧ (m*p)/m=p) ∧
      (S.transition x y=0 → ∀ n, transitionKernelEstimator x y η n = 0) := by
  have hrec := fun x => canonical_recurrentAt_of_meanReturnTime_lt_top S.transition S.transition_row_sum x (hp x)
  have h := sourceMarkov_estimP_full_source_theorem S ir hp μ inferInstance inv
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro y
  have mass := (probabilityMeasure_atom_sum μ inferInstance)
  have pos := invariantENNWeight_pos_of_irreducible S.transition _ inv
    (probabilityENNWeight_finite_nonzero _ mass).2 ir x
  have nonzero := (ENNReal.toReal_pos pos.ne' (measure_ne_top μ {x})).ne'
  have eq : (μ {x}).toReal * (S.transition x y).toReal / (μ {x}).toReal = (S.transition x y).toReal := by field_simp
  have num : ∀ᵐ ω ∂S.measure, 0<S.transition x y → Tendsto
      (fun n => pathTransitionPairCount x y (S.trajectory ω) n/(n:ℝ)) atTop (𝓝 ((μ {x}).toReal*(S.transition x y).toReal)) := by
    by_cases e : 0<S.transition x y
    · exact (sourceMarkov_positive_pair_frequency S ir μ inferInstance inv x y e).mono fun _ h _ => h
    · exact ae_of_all _ fun _ he => (e he).elim
  filter_upwards [sourceMarkov_probability_state_frequency S ir hrec hp μ inferInstance inv x,h,num] with ω den hω numω
  exact ⟨den,fun e => ⟨numω e,by simpa only [eq] using (hω x y).1,eq⟩,(hω x y).2⟩
end ProSto.Markov
