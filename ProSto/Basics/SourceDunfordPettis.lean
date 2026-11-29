import ProSto.Basics.SourceDunfordPettisCompact
import ProSto.Basics.SourceDunfordPettisSequential
import ProSto.Basics.SourceDunfordPettisNecessity

/-!
# Theorem of Dunford–Pettis (ch-rappels.tex, remark lines 974–987)

For every family `(X_i)_{i∈I} ⊂ L¹(Ω, 𝓕, P)` (probability space, real valued,
arbitrary index set, no separability or countable generation assumption), the
following are equivalent:

* `(X_i)` is uniformly integrable (the course's definition
  `lim_{R→∞} sup_i E(|X_i| 1_{|X_i| ≥ R}) = 0`, `SourceUIDefinition`);
* `(X_i)` is relatively compact for `σ(L¹,L^∞)` (its weak closure is compact);
* `(X_i)` is relatively sequentially compact for `σ(L¹,L^∞)` (every sequence of
  members has a subsequence converging weakly in `L¹`).

`σ(L¹,L^∞)` is the coarsest topology on `L¹` making `X ↦ E(X h)` continuous for
every essentially bounded measurable `h` (`source_weakL1_coarsest`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

open DunfordPettis

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `σ(L¹,L^∞)` makes every `X ↦ E(X h)`, `h ∈ L^∞`, continuous. -/
theorem source_weakL1_continuous_pairing (h : LinftyTest P) :
    Continuous (fun X : WeakL1 P => ∫ ω, (ofWeak P X) ω * h.1 ω ∂P) :=
  continuous_pairing P h

/-- `σ(L¹,L^∞)` is the coarsest such topology: any topology on `L¹` making all
the maps `X ↦ E(X h)`, `h ∈ L^∞`, continuous is finer. -/
theorem source_weakL1_coarsest (t : TopologicalSpace (WeakL1 P))
    (ht : ∀ h : LinftyTest P,
      Continuous[t, _] (fun X : WeakL1 P => ∫ ω, (ofWeak P X) ω * h.1 ω ∂P)) :
    t ≤ weakL1Topology P := by
  have : Continuous[t, _] (embed P) := continuous_pi fun h => ht h
  exact continuous_iff_le_induced.1 this

/-- (i) ⇒ (ii). -/
theorem source_dunford_pettis_ui_relCompact [IsProbabilityMeasure P] {I : Type*}
    (X : I → Lp ℝ 1 P) (h : SourceUIDefinition P (fun i => ⇑(X i))) : RelCompact P X := by
  have h' := ((source_ui_criteria_L1 P _ fun i => L1.integrable_coeFn (X i)).1.1 h)
  rw [uiEpsDelta_iff] at h'
  exact relCompact_of_ui X h'.1 h'.2

/-- (iii) ⇒ (i). -/
theorem source_dunford_pettis_relSeqCompact_ui [IsProbabilityMeasure P] {I : Type*}
    (X : I → Lp ℝ 1 P) (h : RelSeqCompact P X) : SourceUIDefinition P (fun i => ⇑(X i)) :=
  (source_ui_criteria_L1 P _ fun i => L1.integrable_coeFn (X i)).1.2
    (uiEpsDelta_of_relSeqCompact X h)

/-- (ii) ⇒ (iii). -/
theorem source_dunford_pettis_relCompact_relSeqCompact [IsProbabilityMeasure P] {I : Type*}
    (X : I → Lp ℝ 1 P) (h : RelCompact P X) : RelSeqCompact P X :=
  relSeqCompact_of_relCompact X h

/-- **Dunford–Pettis**, first equivalence (census claim 487): a family of `L¹`
is uniformly integrable iff it is relatively compact for `σ(L¹,L^∞)`. -/
theorem source_dunford_pettis_ui_iff_relCompact [IsProbabilityMeasure P] {I : Type*}
    (X : I → Lp ℝ 1 P) : SourceUIDefinition P (fun i => ⇑(X i)) ↔ RelCompact P X :=
  ⟨source_dunford_pettis_ui_relCompact X, fun h =>
    source_dunford_pettis_relSeqCompact_ui X (source_dunford_pettis_relCompact_relSeqCompact X h)⟩

/-- **Dunford–Pettis**, second equivalence (census claim 488): a family of `L¹`
is uniformly integrable iff it is relatively sequentially compact for
`σ(L¹,L^∞)`. -/
theorem source_dunford_pettis_ui_iff_relSeqCompact [IsProbabilityMeasure P] {I : Type*}
    (X : I → Lp ℝ 1 P) : SourceUIDefinition P (fun i => ⇑(X i)) ↔ RelSeqCompact P X :=
  ⟨fun h => source_dunford_pettis_relCompact_relSeqCompact X
    (source_dunford_pettis_ui_relCompact X h), source_dunford_pettis_relSeqCompact_ui X⟩

/-- **Dunford–Pettis**: the three properties of the remark are equivalent. -/
theorem source_dunford_pettis_tfae [IsProbabilityMeasure P] {I : Type*} (X : I → Lp ℝ 1 P) :
    List.TFAE [SourceUIDefinition P (fun i => ⇑(X i)), RelCompact P X, RelSeqCompact P X] := by
  tfae_have 1 ↔ 2 := source_dunford_pettis_ui_iff_relCompact X
  tfae_have 1 ↔ 3 := source_dunford_pettis_ui_iff_relSeqCompact X
  tfae_finish

/-! ### Version for integrable random variables -/

theorem sourceUIDefinition_congr_ae {I : Type*} (X X' : I → Ω → ℝ)
    (h : ∀ i, X i =ᵐ[P] X' i) : SourceUIDefinition P X ↔ SourceUIDefinition P X' := by
  have : ∀ i R, sourceAbsTail P (X i) R = sourceAbsTail P (X' i) R := by
    intro i R
    unfold sourceAbsTail
    refine lintegral_congr_ae ?_
    filter_upwards [h i] with ω hω
    simp only [Set.indicator, Set.mem_ofPred_eq, hω]
  unfold SourceUIDefinition
  simp only [this]

/-- Dunford–Pettis for a family of integrable real random variables
`X_i : Ω → ℝ`, through their classes in `L¹`. -/
theorem source_dunford_pettis_tfae_rv [IsProbabilityMeasure P] {I : Type*} (X : I → Ω → ℝ)
    (hX : ∀ i, Integrable (X i) P) :
    List.TFAE [SourceUIDefinition P X, RelCompact P (fun i => (hX i).toL1 (X i)),
      RelSeqCompact P (fun i => (hX i).toL1 (X i))] := by
  have e : SourceUIDefinition P X ↔ SourceUIDefinition P (fun i => ⇑((hX i).toL1 (X i))) :=
    sourceUIDefinition_congr_ae _ _ fun i => (Integrable.coeFn_toL1 (hX i)).symm
  have := source_dunford_pettis_tfae (P := P) (fun i => (hX i).toL1 (X i))
  tfae_have 1 ↔ 2 := e.trans (this.out 1 2)
  tfae_have 1 ↔ 3 := e.trans (this.out 1 3)
  tfae_finish

end ProSto.Basics
