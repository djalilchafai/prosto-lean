import ProSto.Markov.SourceFiniteTransientEscape
import ProSto.Markov.FiniteRecurrenceInvarianceFullSourceTheorem
import ProSto.Markov.SourceClosedSetAbsorbingState

/-! On the original probability space the limiting occupancy of each
recurrent class is its entrance probability, including a possible initial hit. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

private theorem closed_set_occupancy_limit (S : SourceMarkovProcess Ω E) (C : Set E)
    (hc : sourceKernelClassClosed S.transition S.transition_row_sum C) :
    Tendsto (fun n => S.measure {ω | S.trajectory ω n ∈ C}) atTop
      (𝓝 (S.measure {ω | sourcePathFirstHit C (S.trajectory ω) < ⊤})) := by
  classical
  let B (n : ℕ) := {ω | ∃ j ≤ n, S.trajectory ω j ∈ C}
  have mono : Monotone B := fun _ _ h _ ⟨j,hj,hC⟩ => ⟨j,hj.trans h,hC⟩
  have union : (⋃ n, B n) = {ω | sourcePathFirstHit C (S.trajectory ω)<⊤} := by
    ext ω
    simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq,lt_top_iff_ne_top,ne_eq,sourcePathFirstHit_eq_top_iff,not_not]
    exact ⟨fun ⟨_,j,_,hj⟩ => ⟨j,hj⟩,fun ⟨j,hj⟩ => ⟨j,j,le_rfl,hj⟩⟩
  have eq (n : ℕ) : S.measure (B n) = S.measure {ω | S.trajectory ω n ∈ C} := by
    apply measure_congr
    filter_upwards [sourceMarkov_closedSet_absorbing_source S C hc] with ω hω
    apply propext
    constructor
    · rintro ⟨j,hj,hC⟩
      simpa only [Nat.add_sub_of_le hj] using hω j (n-j) hC
    · intro h;exact ⟨n,le_rfl,h⟩
  rw [←union]
  exact (tendsto_measure_iUnion_atTop (μ:=S.measure) mono).congr eq

theorem finite_recurrent_class_capture_weights [Finite E] (S : SourceMarkovProcess Ω E) :
    let K := S.transition
    let hr := S.transition_row_sum
    let R := {y | sourceStateRecurrent K hr y}
    let α := fun q => S.measure {ω | sourcePathFirstHit (sourceRecurrentClassSet K hr q) (S.trajectory ω)<⊤}
    Tendsto (fun n => S.measure {ω | S.trajectory ω n∉R}) atTop (𝓝 0) ∧
      (∀ q, Tendsto (fun n => S.measure {ω | S.trajectory ω n ∈ sourceRecurrentClassSet K hr q}) atTop (𝓝 (α q))) ∧
      (∑' q, α q)=1 := by
  classical
  intro K hr R α
  letI := S.probability
  letI := Fintype.ofFinite (sourceRecurrentClassIndex K hr)
  have closed (q : sourceRecurrentClassIndex K hr) : sourceKernelClassClosed K hr (sourceRecurrentClassSet K hr q) := by
    rw [sourceRecurrentClassSet_eq_class];exact sourceRecurrentClass_closed _ _ _ (sourceRecurrentClassRepresentative_recurrent _ _ _)
  have lim (q : sourceRecurrentClassIndex K hr) := closed_set_occupancy_limit S _ (closed q)
  have closedR : sourceKernelClassClosed K hr R := by
    apply (closedSet_iff_no_exit_edge K hr R).mpr
    intro x hx y hy
    by_contra hn
    exact hy (sourceStateRecurrent_of_leads K hr hx ⟨1,by decide,by simpa only [countableKernelPower_one] using pos_iff_ne_zero.mpr hn⟩)
  have hit := finite_source_first_recurrent_hit_ae S
  have one : Tendsto (fun n => S.measure {ω | S.trajectory ω n ∈ R}) atTop (𝓝 1) := by
    have good : S.measure {ω | sourcePathFirstHit R (S.trajectory ω) < ⊤}=1 :=
      (measure_congr (ae_eq_univ.mpr (ae_iff.mp hit))).trans measure_univ
    simpa only [good] using closed_set_occupancy_limit S R closedR
  have mass (n : ℕ) : ∑ q, S.measure {ω | S.trajectory ω n ∈ sourceRecurrentClassSet K hr q} =
      S.measure {ω | S.trajectory ω n ∈ R} := by
    let F (q : sourceRecurrentClassIndex K hr) := {ω | S.trajectory ω n ∈ sourceRecurrentClassSet K hr q}
    have union : (⋃ q, F q) = {ω | S.trajectory ω n ∈ R} := by
      ext ω;exact Set.mem_iUnion.trans (sourceRecurrent_iff_mem_indexClass K hr _).symm
    rw [←union,measure_iUnion,tsum_fintype]
    · intro q r neq;exact Set.disjoint_left.mpr fun ω hq he => neq (sourceRecurrentClassIndex_unique K hr _ _ _ hq he)
    · intro q;exact (Set.to_countable _).measurableSet.preimage (sourceMarkovProcess_coordinate_measurable S n)
  refine ⟨?_,lim,?_⟩
  · have out := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) one (Or.inl ENNReal.one_ne_top)
    simp only [tsub_self] at out
    apply out.congr
    intro n
    exact (prob_compl_eq_one_sub (μ:=S.measure) (R.to_countable.measurableSet.preimage (sourceMarkovProcess_coordinate_measurable S n))).symm
  · rw [tsum_fintype]
    exact tendsto_nhds_unique ((tendsto_finsetSum Finset.univ (fun q _ => lim q)).congr mass) one

end ProSto.Markov
