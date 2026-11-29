import ProSto.Markov.FiniteAperiodicClassRows
import ProSto.Markov.FiniteClosedClassMixtureEstimate
import ProSto.Markov.SourceMeasureTotalVariationContraction

/-! The limiting law in a reducible finite chain is the mixture of recurrent
class equilibria weighted by original-space class entrance probabilities. -/
open MeasureTheory Set Filter ProSto.Appendices
open scoped ENNReal Topology Classical
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finite_reducible_aperiodic_mixture_limit (S : SourceMarkovProcess Ω E)
    (aper : ∀ q : sourceRecurrentClassIndex S.transition S.transition_row_sum,
      ∃ z : sourceRecurrentClassSet S.transition S.transition_row_sum q,
        sourceKernelPeriod (fun u v : sourceRecurrentClassSet S.transition S.transition_row_sum q =>
          (S.transition u v).toReal) z=1) :
    let K := S.transition
    let hr := S.transition_row_sum
    let C := sourceRecurrentClassSet K hr
    let α := fun q => S.measure {ω | sourcePathFirstHit (C q) (S.trajectory ω)<⊤}
    let M := Measure.sum (fun q => α q • sourceRecurrentClassMeasure K hr q)
    IsProbabilityMeasure M ∧ Tendsto (fun n => sourceTotalVariation
      (S.measure.map (fun ω => S.trajectory ω n)) M) atTop (𝓝 0) := by
  classical
  intro K hr C α M
  let Q := sourceRecurrentClassIndex K hr
  letI := Fintype.ofFinite Q
  letI := S.probability
  letI (q : Q) := sourceRecurrentClassMeasure_probability K hr q
  let R := {z | sourceStateRecurrent K hr z}
  let μ := fun n => S.measure.map (fun ω => S.trajectory ω n)
  letI (n : ℕ) : IsProbabilityMeasure (μ n) := (Measure.isProbabilityMeasure_map_iff (sourceMarkovProcess_coordinate_measurable S n).aemeasurable).mpr S.probability
  obtain ⟨out,classLim,sumWeights⟩ := finite_recurrent_class_capture_weights S
  have prob : IsProbabilityMeasure M := by
    constructor
    simpa [M,Measure.sum_apply,Measure.smul_apply] using sumWeights
  letI := prob
  have setMass (n : ℕ) (B : Set E) : (∑ z, if z∈B then (μ n).real {z} else 0) =
      (S.measure {ω | S.trajectory ω n ∈ B}).toReal := by
    have hs : (Finset.univ.filter (·∈B) : Finset E) = B.toFinset := by ext;simp
    rw [←Finset.sum_filter,hs,sum_measureReal_singleton,Set.coe_toFinset,Measure.real,
      Measure.map_apply (sourceMarkovProcess_coordinate_measurable S n) B.to_countable.measurableSet]
    rfl
  have atom (q : Q) (y : E) : sourceRecurrentClassMeasure K hr q {y} = sourceRecurrentClassLaw K hr q y :=
    Measure.sum_smul_dirac_singleton
  refine ⟨prob,((sourceTotalVariation_convergence_three M μ).2).mp ?_⟩
  intro y
  let p := fun q : Q => (sourceRecurrentClassLaw K hr q y).toReal
  let g := fun z : E => ∑ q : Q, if z∈C q then p q else 0
  have finP n x z := (countableKernelPower_le_one K hr n x z).trans_lt ENNReal.one_lt_top
  have nonneg n x : (countableKernelPower K n x y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (countableKernelPower_le_one K hr n x y)
  have onClass (q : Q) (z : E) (hz : z∈C q) : g z = p q := by
    dsimp only [g]
    rw [Finset.sum_eq_single q,if_pos hz]
    · intro b _ hb
      exact if_neg (fun he => hb (sourceRecurrentClassIndex_unique K hr b q z he hz))
    · simp
  have no (z : E) (hz : z∉R) : g z=0 := by
    apply Finset.sum_eq_zero
    intro q _
    exact if_neg (fun hq => hz ((sourceRecurrent_iff_mem_indexClass K hr z).mpr ⟨q,hq⟩))
  have mixtureAtom : (M {y}).toReal = ∑ q : Q, (α q).toReal * p q := by
    rw [show M {y} = _ from Measure.sum_apply _ (measurableSet_singleton y),tsum_fintype]
    simp only [Measure.smul_apply,smul_eq_mul]
    rw [ENNReal.toReal_sum (fun q _ => ENNReal.mul_ne_top (show α q ≠ ⊤ from measure_ne_top S.measure _) (measure_ne_top (sourceRecurrentClassMeasure K hr q) _))]
    simp only [ENNReal.toReal_mul,atom,p]
    apply Finset.sum_congr <;> simp
  refine finite_class_mixture_limit_estimate R (fun k z => (μ k).real {z})
    (fun n z => (countableKernelPower K n z y).toReal) g _ _ (fun _ _ => ENNReal.toReal_nonneg)
    (fun n z => ⟨ENNReal.toReal_nonneg,nonneg n z⟩) ?_ no ?_ ?_ ?_
  · intro z hz
    obtain ⟨q,hq⟩ := (sourceRecurrent_iff_mem_indexClass K hr z).mp hz
    rw [onClass q z hq]
    exact finite_aperiodic_recurrent_class_rows K hr q (aper q) z hq y
  · have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp out
    simp only [ENNReal.toReal_zero] at lim
    refine lim.congr (fun m => ?_)
    exact (setMass m Rᶜ).symm.trans (Finset.sum_congr rfl (fun z _ => by by_cases hz : z∈R <;> simp [hz]))
  · rw [mixtureAtom]
    have lim (q : Q) := ((ENNReal.tendsto_toReal (measure_ne_top S.measure _)).comp (classLim q)).mul_const (p q)
    refine (tendsto_finsetSum Finset.univ (fun q _ => lim q)).congr (fun m => ?_)
    change (∑ q : Q, (S.measure {ω | S.trajectory ω m ∈ C q}).toReal * p q) = _
    simp_rw [←setMass,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [show g z = _ from rfl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _;by_cases h : z∈C q <;> simp [h]
  · intro m n
    have compose : μ (m+n)=sourceKernelLawMeasure K (μ m) n := by
      calc
        μ (m+n) = sourceKernelLawMeasure K (μ 0) (m+n) := sourceMarkov_timeLaw_eq_initialAction S _
        _ = sourceKernelLawMeasure K (sourceKernelLawMeasure K (μ 0) m) n := (sourceKernelLawMeasure_compose K _ m n).symm
        _ = _ := congrArg (fun η => sourceKernelLawMeasure K η n) (sourceMarkov_timeLaw_eq_initialAction S m).symm
    rw [compose,sourceKernelLawMeasure_singleton,tsum_fintype,ENNReal.toReal_sum
      (fun z _ => ENNReal.mul_ne_top (measure_ne_top (μ m) _) (finP n z y).ne)]
    simp only [ENNReal.toReal_mul,Measure.real]

/-- The two preliminary statements in the complete printed mixture paragraph,
with the same original marginal sequence and original hitting probabilities. -/
theorem finite_chain_invariant_distance_and_capture (S : SourceMarkovProcess Ω E) :
    let K := S.transition
    let hr := S.transition_row_sum
    let μ := fun n => S.measure.map (fun ω => S.trajectory ω n)
    (∀ (π : Measure E), IsProbabilityMeasure π → chapterInvariantMeasure K π → ∀ n,
      sourceTotalVariation (μ (n+1)) π ≤ sourceTotalVariation (μ n) π) ∧
      Tendsto (fun n => S.measure {ω | ¬sourceStateRecurrent K hr (S.trajectory ω n)}) atTop (𝓝 0) ∧
      ∀ q : sourceRecurrentClassIndex K hr,
        Tendsto (fun n => S.measure {ω | S.trajectory ω n ∈ sourceRecurrentClassSet K hr q}) atTop
          (𝓝 (S.measure {ω | sourcePathFirstHit (sourceRecurrentClassSet K hr q) (S.trajectory ω)<⊤})) := by
  intro K hr μ
  have cap := finite_recurrent_class_capture_weights S
  refine ⟨?_,cap.1,cap.2.1⟩
  intro π prob inv n
  letI := prob
  letI := S.probability
  letI : IsProbabilityMeasure (μ 0) := (Measure.isProbabilityMeasure_map_iff
    (sourceMarkovProcess_coordinate_measurable S 0).aemeasurable).mpr S.probability
  let A := fun u v => (K u v).toReal
  have kfin u v := ENNReal.ne_top_of_tsum_ne_top ((hr u).trans_ne ENNReal.one_ne_top) v
  have ar u : ∑' v,A u v=1 := by
    exact (ENNReal.tsum_toReal_eq (kfin u)).symm.trans ((congrArg ENNReal.toReal (hr u)).trans ENNReal.toReal_one)
  have eq : realKernelENN A=K := funext fun u => funext fun v => ENNReal.ofReal_toReal (kfin u v)
  have h := (source_measure_tv_contraction_steps A (fun _ _ => ENNReal.toReal_nonneg) ar π (μ 0)).2.1
  rw [eq] at h
  have step (j : ℕ) : μ j = sourceKernelLawMeasure K (μ 0) j := sourceMarkov_timeLaw_eq_initialAction S j
  rw [step (n+1),step n]
  exact h inv n

end ProSto.Markov
