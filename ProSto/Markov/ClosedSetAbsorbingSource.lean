import ProSto.Markov.SourceRecurrentClassesClosed
import ProSto.Markov.SourceMarkovActualEdgeSupport

/-! Exact source atom ch-markov.tex:911–912: closed state sets are absorbing.
Closedness is the source's zero probability of actual strictly-positive exit.
Absorption is derived simultaneously along the actual original trajectory,
including after an entrance from outside and with arbitrary initial law. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Literal source closedness is equivalent to all-time canonical non-exit
from every starting state in the set. Time zero is supplied by the actual
initial-state law, not included in the positive-exit time by convention. -/
theorem sourceClosedSet_iff_canonical_absorbing_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (F : Set E) :
    sourceKernelClassClosed K hK F ↔
      ∀ x∈F, ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,∀ n,ω n∈F := by
  constructor
  · intro hc x hx
    letI := (canonicalSourceLawFrom K hK x).probability
    have hinit : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,ω 0=x := by
      rw [ae_iff]
      apply (prob_compl_eq_zero_iff
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mpr
      rw [canonicalSourceLawFrom_marginal]
      simp [countableKernelPower]
    have hno : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
        ¬sourcePositiveSetHit Fᶜ ω<⊤ := by
      rw [ae_iff]
      simpa only [not_not] using hc x hx
    filter_upwards [hinit,hno] with ω h0 hn
    intro n
    by_cases hzero : n=0
    · simpa [hzero,h0] using hx
    · by_contra hout
      exact hn ((sourcePositiveSetHit_lt_top_iff _ _).mpr
        ⟨n,Nat.pos_of_ne_zero hzero,hout⟩)
  · intro ha x hx
    have hno : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
        ¬sourcePositiveSetHit Fᶜ ω<⊤ := by
      filter_upwards [ha x hx] with ω hω he
      obtain ⟨n,hn,hout⟩ := (sourcePositiveSetHit_lt_top_iff _ _).mp he
      exact hout (hω n)
    rw [ae_iff] at hno
    simpa only [not_not] using hno

private theorem closedSet_positive_edge_stays
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (F : Set E)
    (hc : sourceKernelClassClosed K hK F) (x : E) (hx : x∈F) (y : E)
    (hpos : 0<K x y) : y∈F := by
  by_contra hy
  have hatom : (canonicalSourceLawFrom K hK x).measure {ω | ω 1=y}=0 := by
    apply measure_mono_null _ (hc x hx)
    intro ω hω
    have hw : ω 1=y := hω
    apply (sourcePositiveSetHit_lt_top_iff _ _).mpr
    exact ⟨1,by omega,by change ω 1∉F; rw [hw]; exact hy⟩
  rw [canonicalSourceLawFrom_marginal] at hatom
  have hpower : countableKernelPower K 1 x y=K x y := by
    simp [countableKernelPower,countableKernelComp]
  rw [hpower] at hatom
  rw [hatom] at hpos
  exact lt_irrefl _ hpos

/-- A closed set absorbs the actual primitive source trajectory once entered,
for all entrance times and future offsets on a single probability-one set.
There is no initial-support or almost-sure entrance premise. -/
theorem sourceMarkov_closedSet_absorbing_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (F : Set E)
    (hc : sourceKernelClassClosed S.transition S.transition_row_sum F) :
    ∀ᵐ ω ∂S.measure,∀ n m : ℕ,
      S.trajectory ω n∈F → S.trajectory ω (n+m)∈F := by
  filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae S] with ω he
  intro n m hn
  induction m with
  | zero => simpa using hn
  | succ m ih =>
    have hh := closedSet_positive_edge_stays S.transition S.transition_row_sum F hc
      (S.trajectory ω (n+m)) ih (S.trajectory ω (n+m+1)) (he (n+m))
    simpa only [Nat.add_assoc] using hh

/-- When the original initial law is supported by a closed set, the actual
trajectory remains there at all times and has zero positive-exit probability.
The initial membership event is derived from the primitive initial atom law. -/
theorem sourceMarkov_closedSet_supported_nonExit_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (F : Set E)
    (hc : sourceKernelClassClosed S.transition S.transition_row_sum F)
    (hsupport : ∀ x, x∉F → S.initialLaw x=0) :
    (∀ᵐ ω ∂S.measure,∀ n : ℕ,S.trajectory ω n∈F) ∧
      S.measure {ω | ∃ n : ℕ,0<n ∧ S.trajectory ω n∉F}=0 := by
  have hi (x : E) : ∀ᵐ ω ∂S.measure,S.trajectory ω 0=x → x∈F := by
    by_cases hx : x∈F
    · exact ae_of_all _ (fun _ _ => hx)
    · have hz : S.measure {ω | S.trajectory ω 0=x}=0 := by
        rw [S.initial_atom]
        exact hsupport x hx
      have hn : ∀ᵐ ω ∂S.measure,S.trajectory ω 0≠x := by
        rw [ae_iff]
        simpa only [not_not] using hz
      filter_upwards [hn] with ω hω he
      exact (hω he).elim
  have hin : ∀ᵐ ω ∂S.measure,S.trajectory ω 0∈F := by
    filter_upwards [ae_all_iff.mpr hi] with ω hω
    exact hω (S.trajectory ω 0) rfl
  have hstay : ∀ᵐ ω ∂S.measure,∀ n : ℕ,S.trajectory ω n∈F := by
    filter_upwards [hin,sourceMarkov_closedSet_absorbing_source S F hc] with ω h0 ha
    intro n
    simpa only [Nat.zero_add] using ha 0 n h0
  refine ⟨hstay,?_⟩
  have hno : ∀ᵐ ω ∂S.measure,¬∃ n : ℕ,0<n ∧ S.trajectory ω n∉F := by
    filter_upwards [hstay] with ω hω ⟨n,hn,hout⟩
    exact hout (hω n)
  rw [ae_iff] at hno
  simpa only [not_not] using hno

end ProSto.Markov
