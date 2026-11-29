import ProSto.Markov.PositiveEdgeKernel

/-! Source `estimP`: the actual adjacent-coordinate law, including null
transitions. The primitive chain's deterministic-time Markov property derives
its past/next factorization and proves that all observed edges belong to F
on one probability-one set. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- One-step Markov factorization against an arbitrary event in the actual
finite observed past. The stopped-law theorem is used only at constant n. -/
theorem sourceMarkovProcess_past_next_joint (S : SourceMarkovProcess Ω E)
    (n : ℕ) (A : Set Ω) (hA : MeasurableSet[sourceMarkovProcessFiltration S n] A) (x y : E) :
    S.measure {ω | ω∈A ∧ S.trajectory ω n=x ∧ S.trajectory ω (n+1)=y} =
      S.transition x y * S.measure {ω | ω∈A ∧ S.trajectory ω n=x} := by
  let T : Ω → WithTop ℕ := fun _ => (n : WithTop ℕ)
  have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T := isStoppingTime_const _ n
  have hAT : MeasurableSet[hT.measurableSpace] A := by
    change MeasurableSet[(isStoppingTime_const (sourceMarkovProcessFiltration S) n).measurableSpace] A
    rw [IsStoppingTime.measurableSpace_const]
    exact hA
  let C : Set (ℕ → E) := {η | η 1=y}
  have hC : MeasurableSet C := (measurableSet_singleton y).preimage (measurable_pi_apply 1)
  have hh := congrArg (fun ν : Measure (ℕ → E) => ν C)
    (sourceMarkov_unnormalized_stopped_image S T hT x A hAT)
  have hm := measurable_generalPathRandomTimeShift S.trajectory (sourceMarkovProcess_coordinate_measurable S) T hT x
  rw [Measure.map_apply hm hC, Measure.restrict_apply (hm hC), Measure.smul_apply, smul_eq_mul] at hh
  have he : generalPathStoppedAtEndpoint S.trajectory T A x = {ω | ω∈A ∧ S.trajectory ω n=x} := by
    ext ω
    simp [generalPathStoppedAtEndpoint, generalPathFiniteStoppedEndpoint, T]
  have hs : sourceMarkovStoppedShift S T x ⁻¹' C ∩ generalPathStoppedAtEndpoint S.trajectory T A x =
      {ω | ω∈A ∧ S.trajectory ω n=x ∧ S.trajectory ω (n+1)=y} := by
    rw [he]
    ext ω
    simp [sourceMarkovStoppedShift, generalPathRandomTimeShift, C, T, and_comm, and_left_comm]
    tauto
  rw [hs, he] at hh
  have hc : (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C = S.transition x y := by
    exact (canonicalSourceLawFrom_marginal S.transition S.transition_row_sum x 1 y).trans (countableKernelPower_one _ _ _)
  rw [hc, mul_comm] at hh
  exact hh

/-- Actual one-step pair marginals, valid from every original initial law. -/
theorem sourceMarkovProcess_adjacent_joint (S : SourceMarkovProcess Ω E) (n : ℕ) (x y : E) :
    S.measure {ω | S.trajectory ω n=x ∧ S.trajectory ω (n+1)=y} =
      S.transition x y * S.measure {ω | S.trajectory ω n=x} := by
  simpa only [Set.mem_univ, true_and] using sourceMarkovProcess_past_next_joint S n Set.univ MeasurableSet.univ x y

/-- Zero entries correspond to null actual adjacent-pair events. -/
theorem sourceMarkovProcess_zero_edge_null (S : SourceMarkovProcess Ω E) (n : ℕ) (x y : E)
    (hzero : S.transition x y=0) :
    S.measure {ω | S.trajectory ω n=x ∧ S.trajectory ω (n+1)=y}=0 := by
  rw [sourceMarkovProcess_adjacent_joint, hzero, zero_mul]

/-- Every original adjacent pair is a positive edge, simultaneously at all
n, almost surely. No source path is silently asserted to be valid everywhere. -/
theorem sourceMarkovProcess_estimP_positive_edges_ae (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure, ∀ n, 0<S.transition (S.trajectory ω n) (S.trajectory ω (n+1)) := by
  apply ae_all_iff.mpr
  intro n
  have hxy (x y : E) : ∀ᵐ ω ∂S.measure,
      S.trajectory ω n=x → S.trajectory ω (n+1)=y → 0<S.transition x y := by
    by_cases h : 0<S.transition x y
    · exact ae_of_all _ fun _ _ _ => h
    · have hz : S.transition x y=0 := le_antisymm (le_of_not_gt h) bot_le
      have hn : ∀ᵐ ω ∂S.measure, ¬(S.trajectory ω n=x ∧ S.trajectory ω (n+1)=y) := by
        rw [ae_iff]
        simpa only [not_not] using sourceMarkovProcess_zero_edge_null S n x y hz
      filter_upwards [hn] with ω hω hx hy
      exact (hω ⟨hx, hy⟩).elim
  have hall : ∀ᵐ ω ∂S.measure, ∀ x y, S.trajectory ω n=x → S.trajectory ω (n+1)=y → 0<S.transition x y :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr (hxy x)
  filter_upwards [hall] with ω hω
  exact hω _ _ rfl rfl

end ProSto.Markov
