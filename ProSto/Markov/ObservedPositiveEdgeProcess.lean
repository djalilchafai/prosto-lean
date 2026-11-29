import ProSto.Markov.SourceMarkovActualEdgeSupport

/-! Source `estimP`: construct the actual observed positive-edge chain on the
original Ω. A fixed fallback is used only on the proved null set of invalid
pairs. Its primitive Markov rule is derived at deterministic original times. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def positiveEdgeLift (K : E → E → ℝ≥0∞) (default : PositiveEdge K) (p : E×E) : PositiveEdge K :=
  if h : 0<K p.1 p.2 then ⟨p,h⟩ else default

def positiveEdgeTrajectory (S : SourceMarkovProcess Ω E) (default : PositiveEdge S.transition)
    (ω : Ω) (n : ℕ) : PositiveEdge S.transition :=
  positiveEdgeLift S.transition default (S.trajectory ω n, S.trajectory ω (n+1))

theorem sourceMarkov_coordinate_measurable_past (S : SourceMarkovProcess Ω E) (n i : ℕ) (hi : i≤n) :
    Measurable[sourceMarkovProcessFiltration S n] (fun ω => S.trajectory ω i) := by
  have hh : Measurable[sourceMarkovProcessFiltration S n] (generalPathPrefix S.trajectory n) := comap_measurable _
  exact (measurable_pi_apply (⟨i, by omega⟩ : Fin (n+1))).comp hh

theorem positiveEdgeTrajectory_coordinate_measurable_past (S : SourceMarkovProcess Ω E)
    (default : PositiveEdge S.transition) (n i : ℕ) (hi : i+1≤n) :
    Measurable[sourceMarkovProcessFiltration S n] (fun ω => positiveEdgeTrajectory S default ω i) :=
  (measurable_of_countable (positiveEdgeLift S.transition default)).comp
    ((sourceMarkov_coordinate_measurable_past S n i (by omega)).prodMk
      (sourceMarkov_coordinate_measurable_past S n (i+1) hi))

theorem positiveEdgeTrajectory_measurable (S : SourceMarkovProcess Ω E) (default : PositiveEdge S.transition) :
    Measurable (positiveEdgeTrajectory S default) := by
  apply measurable_pi_iff.mpr
  intro n
  exact (positiveEdgeTrajectory_coordinate_measurable_past S default (n+1) n le_rfl).mono
    ((sourceMarkovProcessFiltration S).le (n+1)) le_rfl

/-- Actual adjacent pairs and the F-valued trajectory agree at every time on
one common probability-one event. -/
theorem positiveEdgeTrajectory_eq_actual_ae (S : SourceMarkovProcess Ω E) (default : PositiveEdge S.transition) :
    ∀ᵐ ω ∂S.measure, ∀ n, (positiveEdgeTrajectory S default ω n).val =
      (S.trajectory ω n, S.trajectory ω (n+1)) := by
  filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae S] with ω hω n
  simp [positiveEdgeTrajectory, positiveEdgeLift, hω n]

/-- The full observed edge history is known at original time n+1. -/
theorem positiveEdge_history_measurable_past (S : SourceMarkovProcess Ω E)
    (default : PositiveEdge S.transition) (n : ℕ) (a : Fin (n+1) → PositiveEdge S.transition) :
    MeasurableSet[sourceMarkovProcessFiltration S (n+1)]
      {ω | ∀ i : Fin (n+1), positiveEdgeTrajectory S default ω i.val=a i} := by
  have he : {ω | ∀ i : Fin (n+1), positiveEdgeTrajectory S default ω i.val=a i} =
      ⋂ i : Fin (n+1), {ω | positiveEdgeTrajectory S default ω i.val=a i} := by
    ext ω
    simp
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_singleton (a i)).preimage
    (positiveEdgeTrajectory_coordinate_measurable_past S default (n+1) i.val (by omega))

/-- Literal primitive edge transition factorization, including zero original
transition probabilities and null observed edge histories. -/
theorem positiveEdge_history_next_factorization (S : SourceMarkovProcess Ω E)
    (default : PositiveEdge S.transition) (n : ℕ) (a : Fin (n+1) → PositiveEdge S.transition)
    (b : PositiveEdge S.transition) :
    S.measure {ω | (∀ i : Fin (n+1), positiveEdgeTrajectory S default ω i.val=a i) ∧
      positiveEdgeTrajectory S default ω (n+1)=b} =
      positiveEdgeKernel S.transition (a (Fin.last n)) b *
        S.measure {ω | ∀ i : Fin (n+1), positiveEdgeTrajectory S default ω i.val=a i} := by
  let A := {ω | ∀ i : Fin (n+1), positiveEdgeTrajectory S default ω i.val=a i}
  have hA := positiveEdge_history_measurable_past S default n a
  have hg := positiveEdgeTrajectory_eq_actual_ae S default
  have hlast (ω : Ω) (hgood : ∀ j, (positiveEdgeTrajectory S default ω j).val =
      (S.trajectory ω j, S.trajectory ω (j+1))) (ha : ω∈A) :
      S.trajectory ω (n+1)=(a (Fin.last n)).val.2 := by
    have hh := congrArg (fun e : PositiveEdge S.transition => e.val.2) (ha (Fin.last n))
    change (positiveEdgeTrajectory S default ω n).val.2 = (a (Fin.last n)).val.2 at hh
    rw [hgood n] at hh
    exact hh
  by_cases hc : (a (Fin.last n)).val.2=b.val.1
  · have heA : A =ᵐ[S.measure] {ω | ω∈A ∧ S.trajectory ω (n+1)=(a (Fin.last n)).val.2} := by
      filter_upwards [hg] with ω hω
      apply propext
      exact ⟨fun ha => ⟨ha, hlast ω hω ha⟩, fun h => h.1⟩
    have heB : {ω | ω∈A ∧ positiveEdgeTrajectory S default ω (n+1)=b} =ᵐ[S.measure]
        {ω | ω∈A ∧ S.trajectory ω (n+1)=(a (Fin.last n)).val.2 ∧ S.trajectory ω ((n+1)+1)=b.val.2} := by
      filter_upwards [hg] with ω hω
      apply propext
      constructor
      · rintro ⟨ha, hb⟩
        have hh := congrArg Subtype.val hb
        rw [hω (n+1)] at hh
        exact ⟨ha, hlast ω hω ha, congrArg Prod.snd hh⟩
      · rintro ⟨ha, hx, hy⟩
        refine ⟨ha, Subtype.ext ?_⟩
        rw [hω (n+1)]
        exact Prod.ext (hx.trans hc) hy
    change S.measure {ω | ω∈A ∧ positiveEdgeTrajectory S default ω (n+1)=b} = _
    rw [measure_congr heB, sourceMarkovProcess_past_next_joint S (n+1) A hA,
      ← measure_congr heA]
    simp only [positiveEdgeKernel, hc, ite_true]
    rfl
  · have heB : {ω | ω∈A ∧ positiveEdgeTrajectory S default ω (n+1)=b} =ᵐ[S.measure] ∅ := by
      filter_upwards [hg] with ω hω
      apply propext
      constructor
      · rintro ⟨ha, hb⟩
        have hh := congrArg (fun e : PositiveEdge S.transition => e.val.1) hb
        rw [hω (n+1)] at hh
        exact (hc ((hlast ω hω ha).symm.trans hh)).elim
      · exact False.elim
    change S.measure {ω | ω∈A ∧ positiveEdgeTrajectory S default ω (n+1)=b} = _
    rw [measure_congr heB, measure_empty]
    simp [positiveEdgeKernel, hc]

/-- Initial edge masses are the original ν(x)K(x,y), proved from actual
adjacent coordinates rather than supplied as a new initial-law contract. -/
theorem positiveEdge_initial_atom (S : SourceMarkovProcess Ω E) (default : PositiveEdge S.transition)
    (b : PositiveEdge S.transition) :
    S.measure {ω | positiveEdgeTrajectory S default ω 0=b} = positiveEdgeWeight S.transition S.initialLaw b := by
  have he : {ω | positiveEdgeTrajectory S default ω 0=b} =ᵐ[S.measure]
      {ω | S.trajectory ω 0=b.val.1 ∧ S.trajectory ω 1=b.val.2} := by
    filter_upwards [positiveEdgeTrajectory_eq_actual_ae S default] with ω hω
    apply propext
    constructor
    · intro hb
      have hh := congrArg Subtype.val hb
      rw [hω 0] at hh
      exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    · rintro ⟨hx, hy⟩
      apply Subtype.ext
      rw [hω 0]
      exact Prod.ext hx hy
  rw [measure_congr he, sourceMarkovProcess_adjacent_joint, S.initial_atom]
  exact mul_comm _ _

/-- The printed actual F-valued edge chain on the original sample space,
with its primitive history-conditioned Markov rule fully derived. -/
def sourceMarkov_positiveEdgeProcess (S : SourceMarkovProcess Ω E) (default : PositiveEdge S.transition) :
    SourceMarkovProcess Ω (PositiveEdge S.transition) where
  measure := S.measure
  probability := S.probability
  trajectory := positiveEdgeTrajectory S default
  measurable_trajectory := positiveEdgeTrajectory_measurable S default
  initialLaw := positiveEdgeWeight S.transition S.initialLaw
  initialLaw_sum := positiveEdgeWeight_sum S.transition S.transition_row_sum S.initialLaw S.initialLaw_sum
  transition := positiveEdgeKernel S.transition
  transition_row_sum := positiveEdgeKernel_row_sum S.transition S.transition_row_sum
  initial_atom := positiveEdge_initial_atom S default
  markov_conditional := by
    intro n a b hpos
    letI := S.probability
    rw [positiveEdge_history_next_factorization S default n a b,
      ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]

end ProSto.Markov
