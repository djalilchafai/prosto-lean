import ProSto.Markov.SourceCesaroMarginalLaws
import ProSto.Markov.SourceConditionalIteratedTransition
import ProSto.Markov.SourceDiscreteCircleWalk
import ProSto.Markov.PeriodSourceCommunication
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Topology.Instances.ZMod

/-! The deterministic positive step on a finite cyclic group and its periodic laws. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Markov

private instance uniformOfFinset_univ_probability {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  classical
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true_of_mem (fun _ _ => trivial)]
  exact ENNReal.div_self (by simp) (by simp)
variable {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) [NeZero d]

def moduloCycleMatrix (x y : ZMod d) : ℝ≥0∞ := if y = x+1 then 1 else 0

theorem moduloCycle_entries_and_powers :
    (∀ x y : ZMod d, discreteCircleKernel d 1 x {y} = moduloCycleMatrix d x y) ∧
    (∀ x : ZMod d, ∑' y, moduloCycleMatrix d x y = 1) ∧
    (∀ n : ℕ, ∀ x y : ZMod d, countableKernelPower (moduloCycleMatrix d) n x y =
      if y = x+n then 1 else 0) := by
  refine ⟨fun x y => by simp [discreteCircleKernel_atom,moduloCycleMatrix],fun x => by simp [moduloCycleMatrix],?_⟩
  intro n
  induction n with
  | zero => intro x y; simp [countableKernelPower,eq_comm]
  | succ n ih =>
    intro x y
    simp only [countableKernelPower,countableKernelComp,ih,ite_mul,one_mul,zero_mul,tsum_ite_eq']
    simp [moduloCycleMatrix,add_assoc]

theorem moduloCycle_recurrent_uniform :
    let K := moduloCycleMatrix d
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (ZMod d))
    (∀ a b, sourceKernelLeads K a b) ∧ InvariantENNWeight K (fun z => μ {z}) ∧
    CanonicalKernelRecurrent K (moduloCycle_entries_and_powers d).2.1 ∧
    ∀ x, canonicalMeanReturnTime K (moduloCycle_entries_and_powers d).2.1 x < ⊤ := by
  intro K μ
  have hir (a b : ZMod d) : sourceKernelLeads K a b := by
    refine ⟨(b-a).val+d, by have := NeZero.pos d; omega,?_⟩
    rw [(moduloCycle_entries_and_powers d).2.2]
    simp [ZMod.natCast_zmod_val]
  have hm : InvariantENNWeight K (fun z => μ {z}) := by
    intro y
    have he (z : ZMod d) : y = z+1 ↔ z=y-1 := by constructor <;> intro <;> abel_nf at * <;> grind
    simp [μ,K,moduloCycleMatrix,Measure.uniformOfFinset_apply_singleton,he,ite_mul]
  have hr := irreducible_invariantProbability_positiveRecurrent K (moduloCycle_entries_and_powers d).2.1
    (fun z => μ {z}) hm (probabilityMeasure_atom_sum _ inferInstance) hir
  exact ⟨hir, hm, hr.1, fun x => (hr.2 x).1⟩

theorem moduloCycle_periodic_laws (S : SourceMarkovProcess Ω (ZMod d)) (hK : S.transition=moduloCycleMatrix d)
    (n i : ℕ) :
    countableKernelPower S.transition (d*n+i) = countableKernelPower S.transition i ∧
    (∀ x : ZMod d, iteratedTransitionKernel S (d*n+i) x = Measure.dirac (x+i)) ∧
    ∀ x : ZMod d, S.initialLaw x ≠ 0 →
      (S.measure[|{ω | S.trajectory ω 0=x}]).map (fun ω => S.trajectory ω (d*n+i)) =
        Measure.dirac (x+i) := by
  have he (x y : ZMod d) : countableKernelPower S.transition (d*n+i) x y =
      if y=x+i then 1 else 0 := by rw [hK,(moduloCycle_entries_and_powers d).2.2]; simp
  have row (x : ZMod d) : iteratedTransitionKernel S (d*n+i) x = Measure.dirac (x+i) := by
    apply Measure.ext_of_singleton
    intro y
    rw [iteratedTransitionKernel_singleton,he]
    simp [Set.indicator_apply,eq_comm]
  refine ⟨funext fun x => funext fun y => (he x y).trans (by rw [hK,(moduloCycle_entries_and_powers d).2.2]),row,?_⟩
  intro x hx
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S _) (measurableSet_singleton _)]
  exact (source_conditional_transition_singleton S _ x y hx).trans (congrArg (fun m : Measure (ZMod d) => m {y}) (row x))

def moduloCycleMarginal (S : SourceMarkovProcess Ω (ZMod d)) (n : ℕ) :
    ProbabilityMeasure (ZMod d) :=
  ⟨S.measure.map (fun ω => S.trajectory ω n),
    (Measure.isProbabilityMeasure_map_iff (sourceMarkovProcess_coordinate_measurable S n).aemeasurable).mpr S.probability⟩

theorem moduloCycle_cesaro_without_ordinary_limit (hd : 1 < d) :
    ∃ S : SourceMarkovProcess (ℕ → ZMod d) (ZMod d),
      S.initialLaw = (fun x => if x=0 then 1 else 0) ∧ S.transition=moduloCycleMatrix d ∧
      Tendsto (fun n => (sourceCesaroLaw S n).toProbabilityMeasure) atTop
        (𝓝 (Measure.uniformOfFinset (Finset.univ : Finset (ZMod d))).toProbabilityMeasure) ∧
      ¬ ∃ η : ProbabilityMeasure (ZMod d), Tendsto (moduloCycleMarginal d S) atTop (𝓝 η) := by
  let S := sourceMarkovProcess_from_initial_kernel (fun x : ZMod d => if x=0 then 1 else 0)
    (by simp) (moduloCycleMatrix d) (moduloCycle_entries_and_powers d).2.1
  have hK : S.transition = moduloCycleMatrix d := rfl
  have hν : S.initialLaw = (fun x => if x=0 then 1 else 0) := rfl
  obtain ⟨hir,hinv,_,_⟩ := moduloCycle_recurrent_uniform d
  refine ⟨S,hν,hK,source_cesaro_marginal_weak S hir _ hinv,?_⟩
  let L := moduloCycleMarginal d S
  have law (n i : ℕ) : L (d*n+i) = (Measure.dirac (i : ZMod d)).toProbabilityMeasure := by
    apply Subtype.ext
    apply Measure.ext_of_singleton
    intro y
    change S.measure.map (fun ω => S.trajectory ω (d*n+i)) {y} = Measure.dirac (i:ZMod d) {y}
    rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S _) (measurableSet_singleton y)]
    change S.measure {ω | S.trajectory ω (d*n+i) = y} = _
    rw [sourceMarkovProcess_marginal,hν,hK]
    simp only [ite_mul,one_mul,zero_mul,tsum_ite_eq',(moduloCycle_entries_and_powers d).2.2]
    simp [Set.indicator_apply,eq_comm]
  rintro ⟨η,hη⟩
  change Tendsto L atTop (𝓝 η) at hη
  have lim (i : ℕ) : η=(Measure.dirac (i : ZMod d)).toProbabilityMeasure := by
    have grow : Tendsto (fun n : ℕ => d*n+i) atTop atTop :=
      tendsto_atTop_mono' atTop (Eventually.of_forall (fun n => by
        have : n ≤ d*n := Nat.le_mul_of_pos_left _ (by omega)
        exact this.trans (Nat.le_add_right _ _))) tendsto_id
    have hh := hη.comp grow
    simpa only [Function.comp_def,law] using tendsto_nhds_unique hh
      (show Tendsto (L ∘ (fun n : ℕ => d*n+i)) atTop (𝓝 _) by simpa only [Function.comp_def,law] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (Measure.dirac (i:ZMod d)).toProbabilityMeasure) atTop _))
  have : Fact (1 < d) := ⟨hd⟩
  have hc := congrArg (fun p : ProbabilityMeasure (ZMod d) => (p : Measure (ZMod d)) {0}) ((lim 0).symm.trans (lim 1))
  simpa using hc

theorem moduloCycle_exact_period (x : ZMod d) :
    let K := fun a b : ZMod d => (moduloCycleMatrix d a b).toReal
    (∀ n : ℕ, n ∈ PositiveRealReturnTime K x ↔ 0 < n ∧ d ∣ n) ∧ sourceKernelPeriod K x = d := by
  intro K
  have hK (z w : ZMod d) : K z w = if w=z+1 then 1 else 0 := by
    simp [K,moduloCycleMatrix,apply_ite]
  have power (n : ℕ) : ∀ a b : ZMod d, realKernelPower K n a b = if b=a+n then 1 else 0 := by
    induction n with
    | zero => intro a b; simp [realKernelPower,eq_comm]
    | succ n ih =>
      intro a b
      simp only [realKernelPower,realKernelComp,ih,ite_mul,one_mul,zero_mul,tsum_ite_eq']
      simp [hK,add_assoc]
  have mem (n : ℕ) : n ∈ PositiveRealReturnTime K x ↔ 0 < n ∧ d ∣ n := by
    change (0<n ∧ 0<realKernelPower K n x x) ↔ _
    rw [power]
    by_cases h : d ∣ n <;> simp [ZMod.natCast_eq_zero_iff,h]
  have hd : d ∈ PositiveRealReturnTime K x := (mem d).mpr ⟨NeZero.pos _,dvd_rfl⟩
  have gcd := sourceKernelPeriod_gcd_of_nonempty K x ⟨d,hd⟩
  exact ⟨mem,Nat.dvd_antisymm ((gcd _).mpr dvd_rfl d hd) ((gcd _).mp (fun n hn => ((mem n).mp hn).2))⟩

end ProSto.Markov
