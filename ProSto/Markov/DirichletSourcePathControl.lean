import ProSto.Markov.MarkovGeneratorFullSourceTheorem
import ProSto.Markov.AbsorptionSourceFirstHit

/-! Source dirich: the assertion that a chain stays in D before its first
entrance into the outer boundary holds almost surely, not on every arbitrary
path. Derive it from the primitive source Markov rule and the actual boundary.
No good-path or harmonic-before-exit contract is an endpoint premise. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Countable E]

def sourceOuterBoundary (K : E→E→ℝ≥0∞) (D : Set E) : Set E :=
  {y | y∉D ∧ ∃ x∈D, 0 < K x y}

omit [MeasurableSingletonClass E] in
/-- A primitive chain almost surely uses only positive transition entries. -/
theorem sourceMarkovProcess_positive_edges_ae (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure, ∀ n, 0 < S.transition (S.trajectory ω n) (S.trajectory ω (n+1)) := by
  have hstep (n : ℕ) : ∀ᵐ ω ∂S.measure,
      S.transition (S.trajectory ω n) (S.trajectory ω (n+1)) ≠ 0 := by
    have hatom (a : Fin (n+1)→E) (y : E) : ∀ᵐ ω ∂S.measure,
        ((∀ i : Fin (n+1),S.trajectory ω i.val=a i) ∧ S.trajectory ω (n+1)=y) →
          S.transition (a (Fin.last n)) y ≠ 0 := by
      by_cases hz : S.transition (a (Fin.last n)) y=0
      · have hj : S.measure {ω | (∀ i : Fin (n+1),S.trajectory ω i.val=a i) ∧
            S.trajectory ω (n+1)=y}=0 := by
          rw [sourceMarkovProcess_history_next_joint,hz,zero_mul]
        have hnot : ∀ᵐ ω ∂S.measure, ¬ ((∀ i : Fin (n+1),S.trajectory ω i.val=a i) ∧
            S.trajectory ω (n+1)=y) := by
          rw [ae_iff]
          simpa using hj
        filter_upwards [hnot] with ω hω hmem
        exact (hω hmem).elim
      · exact ae_of_all S.measure fun _ _=>hz
    have ha : ∀ᵐ ω ∂S.measure, ∀ a : Fin (n+1)→E, ∀ y : E,
        ((∀ i : Fin (n+1),S.trajectory ω i.val=a i) ∧ S.trajectory ω (n+1)=y) →
          S.transition (a (Fin.last n)) y ≠ 0 :=
      ae_all_iff.mpr (fun a=>ae_all_iff.mpr (hatom a))
    filter_upwards [ha] with ω hω
    exact hω (fun i=>S.trajectory ω i.val) (S.trajectory ω (n+1)) ⟨fun _=>rfl,rfl⟩
  have hall := ae_all_iff.mpr hstep
  filter_upwards [hall] with ω hω n
  exact pos_iff_ne_zero.mpr (hω n)

omit [Countable E] in
/-- The source point initial law fixes the actual original initial coordinate AE. -/
theorem sourceMarkovProcess_initial_point_ae (S : SourceMarkovProcess Ω E) (x : E)
    (hν : S.initialLaw=constructCmPointInitialLaw x) :
    ∀ᵐ ω ∂S.measure, S.trajectory ω 0=x := by
  let := S.probability
  have hs : MeasurableSet {ω | S.trajectory ω 0=x} :=
    (measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S 0)
  have hm : S.measure {ω | S.trajectory ω 0=x}=1 := by
    rw [S.initial_atom,hν]
    simp [constructCmPointInitialLaw]
  rw [ae_iff]
  change S.measure ({ω | S.trajectory ω 0=x}ᶜ)=0
  rw [measure_compl hs (measure_ne_top _ _),hm,measure_univ,tsub_self]

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- Deterministic path implication, applied only on the derived full-measure
set of positive-edge paths below. -/
theorem sourcePath_before_outerBoundary {K : E→E→ℝ≥0∞} {D : Set E} (ω : ℕ→E)
    (hinit : ω 0∈D ∪ sourceOuterBoundary K D)
    (hedges : ∀ n, 0 < K (ω n) (ω (n+1))) :
    ∀ (n : ℕ), (n : WithTop ℕ)<sourcePathFirstHit (sourceOuterBoundary K D) ω → ω n∈D := by
  intro n
  induction n with
  | zero =>
    intro hn
    exact hinit.resolve_right (fun hB=>
      (sourcePathFirstHit_survival _ ω 0).mp hn ⟨0,le_rfl,hB⟩)
  | succ n ih =>
    intro hn
    have hp : ω n∈D := ih (lt_trans (by exact_mod_cast Nat.lt_succ_self n) hn)
    by_contra hnot
    have hB : ω (n+1)∈sourceOuterBoundary K D := ⟨hnot,ω n,hp,hedges n⟩
    exact (sourcePathFirstHit_survival _ ω (n+1)).mp hn ⟨n+1,le_rfl,hB⟩

/-- The actual source good-path statement requires no pointwise path premise. -/
theorem sourceMarkovProcess_before_outerBoundary_ae (S : SourceMarkovProcess Ω E)
    (D : Set E) (x : E) (hx : x∈D ∪ sourceOuterBoundary S.transition D)
    (hν : S.initialLaw=constructCmPointInitialLaw x) :
    ∀ᵐ ω ∂S.measure, ∀ (n : ℕ),
      (n : WithTop ℕ)<sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω) →
        S.trajectory ω n∈D := by
  filter_upwards [sourceMarkovProcess_initial_point_ae S x hν,
    sourceMarkovProcess_positive_edges_ae S] with ω hinit hedges
  exact sourcePath_before_outerBoundary (S.trajectory ω) (hinit.symm ▸ hx) hedges

/-- Harmonicity on D therefore gives the AE cancellation premise for actual
stopped generator sums, without strengthening it to every arbitrary path. -/
theorem sourceMarkovProcess_harmonic_before_exit_ae (S : SourceMarkovProcess Ω E)
    (D : Set E) (x : E) (hx : x∈D ∪ sourceOuterBoundary S.transition D)
    (hν : S.initialLaw=constructCmPointInitialLaw x) (f Pf : E→ℝ)
    (hh : ∀ y∈D,Pf y=f y) :
    ∀ᵐ ω ∂S.measure, ∀ (n : ℕ),
      (n : WithTop ℕ)<sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω) →
        Pf (S.trajectory ω n)=f (S.trajectory ω n) := by
  filter_upwards [sourceMarkovProcess_before_outerBoundary_ae S D x hx hν] with ω hω n hn
  exact hh _ (hω n hn)

end ProSto.Markov
