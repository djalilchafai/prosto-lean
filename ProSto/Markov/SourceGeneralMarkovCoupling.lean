import ProSto.Markov.AperiodicIndependentProductRecurrence
import ProSto.Markov.AbsorptionSourceFirstHit
import ProSto.Markov.SourceMarkovProcessCharacterization

/-! General couplings of source chains, their first meeting, and coalescence. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [Countable E] [MeasurableSingletonClass E]

/-- The two original coordinate processes have the prescribed transition rows. -/
def IsSourceKernelCoupling (P : Measure Ω) (K : E → E → ℝ≥0∞) (Z : Ω → ℕ → E × E) : Prop :=
  ∃ S R : SourceMarkovProcess Ω E,
    S.measure = P ∧ R.measure = P ∧ S.transition = K ∧ R.transition = K ∧
    Z = fun ω n => (S.trajectory ω n, R.trajectory ω n)

omit [Countable E] [MeasurableSingletonClass E] in
theorem source_kernel_coupling_coordinates (P : Measure Ω) (K : E → E → ℝ≥0∞)
    (Z : Ω → ℕ → E × E) :
    IsSourceKernelCoupling P K Z ↔
      (∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.transition = K ∧
        S.trajectory = fun ω n => (Z ω n).1) ∧
      (∃ R : SourceMarkovProcess Ω E, R.measure = P ∧ R.transition = K ∧
        R.trajectory = fun ω n => (Z ω n).2) := by
  constructor
  · rintro ⟨S,R,hs,hr,ks,kr,rfl⟩
    exact ⟨⟨S,hs,ks,rfl⟩,⟨R,hr,kr,rfl⟩⟩
  · rintro ⟨⟨S,hs,ks,hx⟩,⟨R,hr,kr,hy⟩⟩
    exact ⟨S,R,hs,hr,ks,kr,by rw [hx,hy]⟩

omit [Countable E] [MeasurableSingletonClass E] in
theorem source_coupling_kernel_rows {P : Measure Ω} {K : E → E → ℝ≥0∞}
    {Z : Ω → ℕ → E × E} (h : IsSourceKernelCoupling P K Z) : ∀ x, ∑' y, K x y = 1 := by
  obtain ⟨S,_,_,_,hk,_,_⟩ := h
  exact hk ▸ S.transition_row_sum

/-- First meeting time on the original coupled paths. -/
def sourceCouplingMeetingTime (Z : Ω → ℕ → E × E) (ω : Ω) : WithTop ℕ :=
  sourcePathFirstHit couplingDiagonal (Z ω)

theorem source_coupling_meeting_time {P : Measure Ω} {K : E → E → ℝ≥0∞}
    {Z : Ω → ℕ → E × E} (h : IsSourceKernelCoupling P K Z) :
    Measurable (sourceCouplingMeetingTime Z) ∧
    ∀ ω, sourceCouplingMeetingTime Z ω =
      sInf ((fun n : ℕ => (n : WithTop ℕ)) '' {n | (Z ω n).1 = (Z ω n).2}) ∧
      (sourceCouplingMeetingTime Z ω = ⊤ ↔ ∀ n, (Z ω n).1 ≠ (Z ω n).2) := by
  classical
  obtain ⟨S,R,_,_,_,_,rfl⟩ := h
  let Z := fun ω n => (S.trajectory ω n, R.trajectory ω n)
  have mz : Measurable Z := Measurable.of_eval fun n =>
    (sourceMarkovProcess_coordinate_measurable S n).prodMk (sourceMarkovProcess_coordinate_measurable R n)
  constructor
  · apply measurable_to_countable'
    intro t
    have he : (sourceCouplingMeetingTime Z) ⁻¹' {t} =
        (fun ω => ENat.toENNReal (sourceCouplingMeetingTime Z ω)) ⁻¹' {ENat.toENNReal t} := by
      ext ω
      exact ENat.toENNReal_strictMono.injective.eq_iff.symm
    rw [he]
    exact ((measurable_sourcePathFirstHit_value couplingDiagonal (Set.to_countable _).measurableSet).comp mz)
      (measurableSet_singleton _)
  intro ω
  constructor
  · change sourcePathFirstHit couplingDiagonal (Z ω) = _
    unfold sourcePathFirstHit
    split_ifs with hit
    · apply le_antisymm
      · apply le_sInf
        rintro _ ⟨n,hn,rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.find_min' hit hn)
      · exact sInf_le ⟨_, Nat.find_spec hit, rfl⟩
    · rw [show {n | (Z ω n).1 = (Z ω n).2} = ∅ by
            exact Set.eq_empty_iff_forall_notMem.mpr fun n hn => hit ⟨n,hn⟩,
          Set.image_empty, sInf_empty]
  · exact (sourcePathFirstHit_eq_top_iff couplingDiagonal (Z ω)).trans not_exists

/-- A coalescent coupling stays on the diagonal after its first meeting. -/
def IsSourceCoalescent (Z : Ω → ℕ → E × E) : Prop :=
  ∀ ω (n : ℕ), sourceCouplingMeetingTime Z ω ≤ (n : WithTop ℕ) → (Z ω n).1 = (Z ω n).2

omit [MeasurableSpace Ω] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
theorem source_coupling_survival_events (Z : Ω → ℕ → E × E) :
    (∀ n : ℕ, {ω | (n : WithTop ℕ) < sourceCouplingMeetingTime Z ω} ⊆
      {ω | (Z ω n).1 ≠ (Z ω n).2}) ∧
    (IsSourceCoalescent Z ↔ ∀ n : ℕ, {ω | (n : WithTop ℕ) < sourceCouplingMeetingTime Z ω} =
      {ω | (Z ω n).1 ≠ (Z ω n).2}) := by
  have incl (n : ℕ) : {ω | (n : WithTop ℕ) < sourceCouplingMeetingTime Z ω} ⊆
      {ω | (Z ω n).1 ≠ (Z ω n).2} := by
    intro ω h he
    exact (sourcePathFirstHit_survival couplingDiagonal (Z ω) n).1 h ⟨n,le_rfl,he⟩
  refine ⟨incl,?_,?_⟩
  · intro h n
    exact Set.Subset.antisymm (incl n) fun ω hne => lt_of_not_ge fun hn => hne (h ω n hn)
  · intro h ω n hn
    by_contra hne
    have hm : ω ∈ {w | (Z w n).1 ≠ (Z w n).2} := hne
    rw [← h n] at hm
    exact (not_lt_of_ge hn) hm

end ProSto.Markov
