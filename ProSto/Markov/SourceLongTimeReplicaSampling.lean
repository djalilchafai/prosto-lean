import ProSto.Markov.SourceInvariantMassEstimators
import ProSto.Markov.SourceDoblinTwoLawConclusion
import ProSto.Markov.SourceMarginalSemigroup

/-! Along-time and across-replica estimates of an invariant law from the same
observed array of independent trajectories. -/
open Filter MeasureTheory ProbabilityTheory Set ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem stationary_row_and_forward_iteration (K : E → E → ℝ) (hn : ∀ x y,0≤K x y)
    (hr : ∀ x,∑' y,K x y=1) (hi : RealKernelIrreducible K) (z : E)
    (aper : sourceKernelPeriod K z=1) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    let Q := realKernelENN K
    (∀ x y, Tendsto (fun n => realKernelPower K n x y) atTop (𝓝 (μ {y}).toReal)) ∧
    ∀ ν : Measure E, IsProbabilityMeasure ν → ∀ v : ℕ → Measure E,
      v 0=ν → (∀ n, v (n+1)=sourceKernelLawMeasure Q (v n) 1) →
        (∀ n,v n=sourceKernelLawMeasure Q ν n) ∧ Tendsto (fun n => sourceTotalVariation (v n) μ) atTop (𝓝 0) := by
  intro Q
  have rows := sourcePeriodENN_rows K hn hr
  have irr (x y) : sourceKernelLeads Q x y := by
    obtain ⟨n,hn',hp⟩ := hi x y
    exact ⟨n,hn',(realKernelPower_pos_iff_countableKernelPower_pos K hn (realKernelPower_bounds_and_convolution_summable K hn hr).2 _ _ _).mp hp⟩
  have pos := (irreducible_invariantProbability_positiveRecurrent Q rows _ inv (probabilityMeasure_atom_sum μ inferInstance) irr).2
  have cv := cv_aper_full_source_theorem K hn hr hi z aper (fun x => (pos x).1) μ inferInstance inv
  refine ⟨cv.2.2,?_⟩
  intro ν hp v v0 step
  have eq (n) : v n=sourceKernelLawMeasure Q ν n := by
    induction n with
    | zero =>
      rw [v0]
      exact (congrArg (fun f : Measure E →ₗ[ℝ≥0∞] Measure E => f ν) (markovLawOperator_semigroup Q rows).1).symm
    | succ n ih => rw [step,ih,sourceKernelLawMeasure_compose]
  exact ⟨eq,by simpa only [eq] using cv.1 ν hp⟩

theorem long_time_independent_replica_sampling (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hn : ∀ x y,0≤K x y) (hr : ∀ x,∑' y,K x y=1)
    (hi : RealKernelIrreducible K) (z : E) (aper : sourceKernelPeriod K z=1)
    (sk : S.transition=realKernelENN K) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (P : Measure Ω') [IsProbabilityMeasure P] (W : ℕ → Ω' → ℕ → E)
    (meas : ∀ j,Measurable (W j)) (law : ∀ j,P.map (W j)=S.measure.map S.trajectory)
    (ind : iIndepFun W P) :
    let ℓ := fun n => S.measure.map (fun ω => S.trajectory ω n)
    (∀ x, Tendsto (fun n => (ℓ n {x}).toReal) atTop (𝓝 (μ {x}).toReal)) ∧
    ∀ᵐ ω ∂P, (∀ j x, Tendsto (fun n : ℕ => (singletonVisitCount x (W j ω) n:ℝ)/n) atTop (𝓝 (μ {x}).toReal)) ∧
      ∀ n x, Tendsto (fun m : ℕ => (∑ j ∈ Finset.range m, if W j ω n=x then (1:ℝ) else 0)/m)
        atTop (𝓝 (ℓ n {x}).toReal) := by
  intro ℓ
  let := S.probability
  have irr (a b) : sourceKernelLeads S.transition a b := by
    obtain ⟨n,h,hp⟩ := hi a b
    exact ⟨n,h,sk ▸ (realKernelPower_pos_iff_countableKernelPower_pos K hn (realKernelPower_bounds_and_convolution_summable K hn hr).2 _ _ _).mp hp⟩
  have invS : InvariantENNWeight S.transition (fun x => μ {x}) := sk ▸ inv
  let law0 := S.measure.map (fun ω => S.trajectory ω 0)
  have eq (n) : ℓ n = sourceKernelLawMeasure (realKernelENN K) law0 n := by
    rw [←sk]; exact sourceMarkov_timeLaw_eq_initialAction S n
  have tv := (doblin_two_law_stationary_substitution K hn hr hi z aper μ inv).2.2 law0 ((Measure.isProbabilityMeasure_map_iff (sourceMarkovProcess_coordinate_measurable S 0).aemeasurable).mpr S.probability)
  have lim : ∀ x, Tendsto (fun n => (ℓ n {x}).toReal) atTop (𝓝 (μ {x}).toReal) := by
    let _ (n) : IsProbabilityMeasure (ℓ n) := (Measure.isProbabilityMeasure_map_iff (sourceMarkovProcess_coordinate_measurable S n).aemeasurable).mpr S.probability
    apply (sourceTotalVariation_convergence_three μ ℓ).2.mpr
    simpa only [eq] using tv
  have paths (j) : IdentDistrib (W j) S.trajectory P S.measure := ⟨(meas j).aemeasurable,S.measurable_trajectory.aemeasurable,law j⟩
  have along (j x) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (singletonVisitCount x (W j ω) n:ℝ)/n) atTop (𝓝 (μ {x}).toReal) := by
    have h := ((ergodic_time_space_identity S irr μ invS (fun _ => 0) (by simp)).2.2.2 x).2.2
    have mh : MeasurableSet {w : ℕ → E | Tendsto (fun n : ℕ => (singletonVisitCount x w n:ℝ)/n) atTop (𝓝 (μ {x}).toReal)} :=
      measurableSet_tendsto _ (fun n => ((measurable_of_countable (fun t : ℕ => (t:ℝ))).comp (by
        unfold singletonVisitCount
        exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite ((measurableSet_singleton x).preimage (measurable_pi_apply j)) measurable_const measurable_const)).div_const _)
    exact (paths j).symm.ae_mem_snd mh h
  have across (n x) : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ j ∈ Finset.range m, if W j ω n=x then (1:ℝ) else 0)/m)
        atTop (𝓝 (ℓ n {x}).toReal) := by
    let f := fun w : ℕ → E => if w n=x then (1:ℝ) else 0
    have mf : Measurable f := Measurable.ite ((measurableSet_singleton x).preimage (measurable_pi_apply n)) measurable_const measurable_const
    have same (j) := (paths j).comp mf
    have same0 (j) := (same j).trans (same 0).symm
    have bounded : Integrable (f ∘ W 0) P := (integrable_const (1:ℝ)).mono' (mf.comp (meas 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simp [f]; split <;> norm_num)
    have h := (ProSto.Martingales.iidStrongLaw_reverse_source (fun j => f ∘ W j) (fun j => mf.comp (meas j))
      (ind.comp (fun _ => f) (fun _ => mf)) same0 bounded).1
    have mean : (∫ ω, (f ∘ W 0) ω ∂P) = (ℓ n {x}).toReal := by
      rw [(same 0).integral_eq]
      have equal : (f ∘ S.trajectory) = ((fun ω => S.trajectory ω n) ⁻¹' {x}).indicator (fun _ => (1:ℝ)) := by
        funext ω
        by_cases he : S.trajectory ω n=x
        · simpa only [Function.comp_apply,f,ite_eq_left he] using (indicator_of_mem (show ω ∈ ((fun ω => S.trajectory ω n) ⁻¹' {x}) from he) (fun _ : Ω => (1:ℝ))).symm
        · simpa only [Function.comp_apply,f,ite_eq_right he] using (indicator_of_notMem (show ω ∉ ((fun ω => S.trajectory ω n) ⁻¹' {x}) from he) (fun _ : Ω => (1:ℝ))).symm
      rw [equal,integral_indicator ((measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S n))]
      simp [ℓ,measureReal_def,Measure.map_apply (sourceMarkovProcess_coordinate_measurable S n) (measurableSet_singleton x)]
    rwa [mean] at h
  exact ⟨lim,(ae_all_iff.mpr (fun j => ae_all_iff.mpr (along j))).and
    (ae_all_iff.mpr (fun n => ae_all_iff.mpr (across n)))⟩

end ProSto.Markov
