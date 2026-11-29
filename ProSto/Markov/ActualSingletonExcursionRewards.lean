import ProSto.Markov.ErgoretFullSourceTheorem

/-! Source `lgn-markov`: literal rewards in the actual successive singleton
excursions. Measurability in their terminal stopped past, fresh law and mutual
independence are derived from the original recurrent chain. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def pathRewardSum (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∑ i ∈ Finset.range n, f (ω i)

theorem pathRewardSum_measurable_natural (f : E → ℝ) (n : ℕ) :
    Measurable[constructCmNaturalPathFiltration n] (pathRewardSum f n) := by
  let g : (Fin (n+1) → E) → ℝ := fun a => ∑ i : Fin n, f (a ⟨i.val, by omega⟩)
  have hg : Measurable g := measurable_of_countable _
  have hp : Measurable[constructCmNaturalPathFiltration n]
      (ProSto.Poisson.nonExplosionPathPrefixE n : (ℕ → E) → Fin (n+1) → E) :=
    comap_measurable _
  convert hg.comp hp using 1
  funext ω
  simp only [g, pathRewardSum, Function.comp_apply, ProSto.Poisson.nonExplosionPathPrefixE]
  exact Finset.sum_range _

def singletonStoppedReward (x : E) (f : E → ℝ) (k : ℕ) (ω : ℕ → E) : ℝ :=
  if actualSuccessiveSetReturnTime {x} k ω = ⊤ then 0 else
    stoppedValue (pathRewardSum f) (actualSuccessiveSetReturnTime {x} k) ω

def singletonExcursionReward (x : E) (f : E → ℝ) (k : ℕ) (ω : ℕ → E) : ℝ :=
  singletonStoppedReward x f (k+1) ω - singletonStoppedReward x f k ω

theorem singletonStoppedReward_of_some (x : E) (f : E → ℝ) (k t : ℕ) (ω : ℕ → E)
    (ht : actualSuccessiveSetReturn {x} k ω = some t) :
    singletonStoppedReward x f k ω = pathRewardSum f t ω := by
  simp [singletonStoppedReward, actualSuccessiveSetReturnTime, ht, stoppedValue]
  rw [WithTop.untopA_eq_untop (by simp)]
  rfl

@[simp] theorem singletonStoppedReward_zero (x : E) (f : E → ℝ) (ω : ℕ → E) :
    singletonStoppedReward x f 0 ω = 0 := by
  rw [singletonStoppedReward_of_some x f 0 0 ω (actualSuccessiveSetReturn_zero {x} ω)]
  simp [pathRewardSum]

theorem singletonStoppedReward_measurable_stopped (x : E) (f : E → ℝ) (j k : ℕ) (hjk : j ≤ k) :
    Measurable[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace]
      (singletonStoppedReward x f j) := by
  have hj := actualSuccessiveSetReturnTime_isStoppingTime ({x} : Set E) j
  have hk := actualSuccessiveSetReturnTime_isStoppingTime ({x} : Set E) k
  have hu : StronglyAdapted constructCmNaturalPathFiltration (pathRewardSum f) :=
    fun n => (pathRewardSum_measurable_natural f n).stronglyMeasurable
  have hr : Measurable[hj.measurableSpace] (singletonStoppedReward x f j) :=
    Measurable.ite ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage hj.measurable)
      measurable_const (measurable_stoppedValue hu.isStronglyProgressive_of_discrete hj)
  exact hr.mono
    (hj.measurableSpace_mono hk (fun ω => actualSuccessiveSetReturnTime_monotone {x} ω hjk)) le_rfl

theorem singletonExcursionReward_measurable_stopped (x : E) (f : E → ℝ) (j k : ℕ) (hjk : j+1 ≤ k) :
    Measurable[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace]
      (singletonExcursionReward x f j) :=
  (singletonStoppedReward_measurable_stopped x f (j+1) k hjk).sub
    (singletonStoppedReward_measurable_stopped x f j k (by omega))

theorem singletonExcursionReward_measurable (x : E) (f : E → ℝ) (k : ℕ) :
    Measurable (singletonExcursionReward x f k) :=
  (singletonExcursionReward_measurable_stopped x f k (k+1) le_rfl).mono
    (actualSuccessiveSetReturnTime_isStoppingTime {x} (k+1)).measurableSpace_le le_rfl

/-- The source sum of excursions telescopes to the original reward sum. -/
theorem singletonExcursionReward_sum (x : E) (f : E → ℝ) (ω : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.range n, singletonExcursionReward x f k ω = singletonStoppedReward x f n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, singletonExcursionReward]; ring

theorem singletonExcursionReward_zero_of_hit (x : E) (f : E → ℝ) (ω : ℕ → E) (u : ℕ)
    (hu : actualFirstPositiveSetHit {x} ω = some u) :
    singletonExcursionReward x f 0 ω = pathRewardSum f u ω := by
  have ht := actualSuccessiveSetReturn_step ({x} : Set E) 0 0 ω
    (actualSuccessiveSetReturn_zero {x} ω)
  simp only [zero_add, hu, Option.map_some] at ht
  rw [singletonExcursionReward, singletonStoppedReward_zero, sub_zero]
  exact singletonStoppedReward_of_some x f 1 u ω ht

/-- Every actual excursion reward equals the first reward of the fresh path
on the recurrent probability-one event. -/
theorem singletonExcursionReward_eq_fresh_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (k : ℕ) :
    singletonExcursionReward x f k =ᵐ[(canonicalSourceLawFrom K hK x).measure]
      fun ω => singletonExcursionReward x f 0
        (sourceMarkovStoppedShift (finiteSetCanonicalSourceProcess K hK x)
          (actualSuccessiveSetReturnTime {x} k) x ω) := by
  filter_upwards [canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec] with ω hω
  obtain ⟨t, ht, _⟩ := hω k
  obtain ⟨s, hs, _⟩ := hω (k+1)
  have hstep := actualSuccessiveSetReturn_step ({x} : Set E) k t ω ht
  have hshift : sourceMarkovStoppedShift (finiteSetCanonicalSourceProcess K hK x)
      (actualSuccessiveSetReturnTime {x} k) x ω = fun i => ω (t+i) := by
    funext i
    simp [sourceMarkovStoppedShift, generalPathRandomTimeShift,
      finiteSetCanonicalSourceProcess, actualSuccessiveSetReturnTime, ht]
  rw [hshift]
  cases hu : actualFirstPositiveSetHit {x} (fun i => ω (t+i)) with
  | none => rw [hu, Option.map_none, hs] at hstep; contradiction
  | some u =>
    rw [hu, Option.map_some, hs] at hstep
    have hsu : s = t+u := Option.some.inj hstep
    rw [singletonExcursionReward, singletonStoppedReward_of_some x f (k+1) s ω hs,
      singletonStoppedReward_of_some x f k t ω ht, hsu,
      singletonExcursionReward_zero_of_hit x f _ u hu]
    simp only [pathRewardSum, Finset.sum_range_add, add_sub_cancel_left]

/-- All actual excursion rewards have the first excursion's distribution. -/
theorem singletonExcursionReward_identDistrib
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (k : ℕ) :
    IdentDistrib (singletonExcursionReward x f k) (singletonExcursionReward x f 0)
      (canonicalSourceLawFrom K hK x).measure (canonicalSourceLawFrom K hK x).measure := by
  let S := finiteSetCanonicalSourceProcess K hK x
  let T := actualSuccessiveSetReturnTime ({x} : Set E) k
  let shift := sourceMarkovStoppedShift S T x
  have hm : Measurable shift := measurable_generalPathRandomTimeShift S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) T
    (actualSuccessiveSetReturnTime_isStoppingTime {x} k) x
  have hmap := (canonical_recurrent_singleton_regeneration K hK x hrec k).1
  refine ⟨(singletonExcursionReward_measurable x f k).aemeasurable,
    (singletonExcursionReward_measurable x f 0).aemeasurable, ?_⟩
  rw [Measure.map_congr (singletonExcursionReward_eq_fresh_ae K hK x hrec f k)]
  change Measure.map (singletonExcursionReward x f 0 ∘ shift) S.measure = _
  rw [← Measure.map_map (singletonExcursionReward_measurable x f 0) hm, hmap]

/-- Fresh rewards factor against every actual stopped-past event. -/
theorem singletonExcursionReward_stopped_factorization
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (k : ℕ)
    (A : Set (ℕ → E))
    (hA : MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace] A)
    (C : Set ℝ) (hC : MeasurableSet C) :
    (canonicalSourceLawFrom K hK x).measure ((singletonExcursionReward x f k) ⁻¹' C ∩ A) =
      (canonicalSourceLawFrom K hK x).measure ((singletonExcursionReward x f k) ⁻¹' C) *
        (canonicalSourceLawFrom K hK x).measure A := by
  let shift := sourceMarkovStoppedShift (finiteSetCanonicalSourceProcess K hK x)
    (actualSuccessiveSetReturnTime {x} k) x
  let B := (singletonExcursionReward x f 0 ∘ shift) ⁻¹' C
  have hB : MeasurableSet[MeasurableSpace.comap shift MeasurableSpace.pi] B :=
    ((singletonExcursionReward_measurable x f 0).comp (comap_measurable shift)) hC
  have hind := (canonical_recurrent_singleton_regeneration K hK x hrec k).2
  rw [Indep_iff] at hind
  have hh := hind B A hB hA
  have he : (singletonExcursionReward x f k) ⁻¹' C =ᵐ[(canonicalSourceLawFrom K hK x).measure] B := by
    filter_upwards [singletonExcursionReward_eq_fresh_ae K hK x hrec f k] with ω hω
    apply propext
    change singletonExcursionReward x f k ω ∈ C ↔ singletonExcursionReward x f 0 (shift ω) ∈ C
    change singletonExcursionReward x f k ω = singletonExcursionReward x f 0 (shift ω) at hω
    rw [hω]
  rw [measure_congr (he.inter (Filter.Eventually.of_forall fun _ => rfl)), measure_congr he]
  exact hh

/-- Mutual independence, derived from regeneration and terminal measurability. -/
theorem singletonExcursionReward_iIndepFun
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) :
    iIndepFun (singletonExcursionReward x f) (canonicalSourceLawFrom K hK x).measure := by
  letI := (canonicalSourceLawFrom K hK x).probability
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets hm; simp
  | insert k s hlt ih =>
    intro sets hm
    have hnot : k ∉ s := by intro hk; exact (lt_irrefl k) (hlt k hk)
    have hA : MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace]
        (⋂ j ∈ s, (singletonExcursionReward x f j) ⁻¹' sets j) := by
      apply Finset.measurableSet_biInter
      intro j hj
      exact (singletonExcursionReward_measurable_stopped x f j k (by have := hlt j hj; omega))
        (hm j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert, Finset.prod_insert hnot,
      singletonExcursionReward_stopped_factorization K hK x hrec f k _ hA _ (hm k (Finset.mem_insert_self _ _))]
    rw [ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))]

end ProSto.Markov
