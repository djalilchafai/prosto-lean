import Mathlib.Probability.Independence.InfinitePi
import ProSto.Markov.FiniteSetTraceStoppedHistory
import ProSto.Markov.SourceStoppingFiberWord
import ProSto.Markov.SourceRootedExcursionDecomposition
import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! Excursion independence with an incomplete final excursion, as in
`ch-markov.tex` lines 667–671. Every completed excursion is recorded through
its first return, then padded with the root. When there is no return its
record is the entire remaining path. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E Ω : Type*}

private def padExcursion (x : E) (m : ℕ) (w : ℕ → E) (i : ℕ) : E :=
  if i ≤ m then w i else x

/-- One path-valued excursion. The padding of a completed excursion is
unambiguous since the first positive return to x locates its endpoint. -/
def firstExcursionRecord (x : E) (w : ℕ → E) : ℕ → E :=
  match actualFirstPositiveSetHit {x} w with
  | none => w
  | some m => padExcursion x m w

def excursionReturns (x : E) : Set (ℕ → E) := {w | ∃ i : ℕ, 0 < i ∧ w i = x}

private def completedRecord (x : E) (B : Set (ℕ → E)) : Set (ℕ → E) :=
  (firstExcursionRecord x) ⁻¹' B ∩ {w | actualPositiveSetHitTime {x} w ≠ ⊤}

/-- Observe the records in the given list, each of which must end in a
return. Then observe one more record, which may be finite or incomplete. -/
def observedExcursionTests (x : E) : List (Set (ℕ → E)) → Set (ℕ → E) → Set (ℕ → E)
  | [], D => (firstExcursionRecord x) ⁻¹' D
  | B :: bs, D => (generalPathRandomTimeShift id (actualPositiveSetHitTime {x}) x) ⁻¹'
      observedExcursionTests x bs D ∩ completedRecord x B

theorem firstExcursionRecord_returns (x : E) (w : ℕ → E) :
    firstExcursionRecord x w ∈ excursionReturns x ↔ actualPositiveSetHitTime {x} w ≠ ⊤ := by
  have hs := actualFirstPositiveSetHit_spec {x} w
  cases ht : actualFirstPositiveSetHit {x} w with
  | none =>
    rw [ht] at hs
    simp only [actualPositiveSetHitTime, ht, ne_eq, not_true_eq_false, iff_false]
    rintro ⟨i, hi, hx⟩
    exact hs i hi (by simpa [firstExcursionRecord, ht] using hx)
  | some m =>
    rw [ht] at hs
    refine ⟨fun _ => by simp [actualPositiveSetHitTime, ht], fun _ => ⟨m, hs.1, ?_⟩⟩
    simpa [firstExcursionRecord, ht, padExcursion] using hs.2.1

/-- A completed record retains every coordinate through its actual return,
and a nonreturning record retains every coordinate forever. -/
theorem firstExcursionRecord_at_return (x : E) (w : ℕ → E) :
    (∀ m, actualFirstPositiveSetHit {x} w = some m →
      (∀ i, i ≤ m → firstExcursionRecord x w i = w i) ∧
      (∀ i, m < i → firstExcursionRecord x w i = x)) ∧
    (actualFirstPositiveSetHit {x} w = none → firstExcursionRecord x w = w) := by
  constructor
  · intro m hm
    exact ⟨fun i hi => by simp [firstExcursionRecord, hm, padExcursion, hi],
      fun i hi => by simp [firstExcursionRecord, hm, padExcursion, not_le.mpr hi]⟩
  · intro hm
    simp [firstExcursionRecord, hm]

variable [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

private theorem measurable_pad (x : E) (m : ℕ) :
    Measurable[constructCmNaturalPathFiltration (E := E) m] (padExcursion x m) := by
  apply (@measurable_pi_iff _ ℕ (fun _ => E) (constructCmNaturalPathFiltration m) _ _).mpr
  intro i
  by_cases h : i ≤ m
  · have hp : Measurable[constructCmNaturalPathFiltration (E := E) m]
        (ProSto.Poisson.nonExplosionPathPrefixE m) := comap_measurable _
    simpa [padExcursion, h, Function.comp_def, ProSto.Poisson.nonExplosionPathPrefixE] using
      (measurable_pi_apply (⟨i, by omega⟩ : Fin (m+1))).comp hp
  · simp [padExcursion, h]

private theorem completedRecord_stopped (x : E) (B : Set (ℕ → E)) (hB : MeasurableSet B) :
    MeasurableSet[(actualPositiveSetHitTime_isStoppingTime {x}).measurableSpace] (completedRecord x B) := by
  let T := actualPositiveSetHitTime ({x} : Set E)
  have he : completedRecord x B = ⋃ m : ℕ, (padExcursion x m) ⁻¹' B ∩ {w | T w = m} := by
    ext w
    cases h : actualFirstPositiveSetHit {x} w <;>
      simp [completedRecord, T, actualPositiveSetHitTime, firstExcursionRecord, h]
  rw [he]
  apply MeasurableSet.iUnion
  intro m
  exact ((actualPositiveSetHitTime_isStoppingTime {x}).measurableSet_inter_eq_iff _ m).2
    (((measurable_pad x m) hB).inter ((actualPositiveSetHitTime_isStoppingTime {x}).measurableSet_eq m))

private theorem completedRecord_measurable (x : E) (B : Set (ℕ → E)) (hB : MeasurableSet B) :
    MeasurableSet (completedRecord x B) :=
  (actualPositiveSetHitTime_isStoppingTime {x}).measurableSpace_le _ (completedRecord_stopped x B hB)

theorem firstExcursionRecord_measurable (x : E) : Measurable (firstExcursionRecord x) := by
  intro B hB
  have he : (firstExcursionRecord x) ⁻¹' B =
      completedRecord x B ∪ (B ∩ (completedRecord x Set.univ)ᶜ) := by
    ext w
    cases h : actualFirstPositiveSetHit {x} w <;>
      simp [completedRecord, actualPositiveSetHitTime, firstExcursionRecord, h]
  rw [he]
  exact (completedRecord_measurable x B hB).union (hB.inter (completedRecord_measurable x _ .univ).compl)

omit [Countable E] in
private theorem returns_measurable (x : E) : MeasurableSet (excursionReturns x) := by
  have he : excursionReturns x = ⋃ i : ℕ, ⋃ (_ : 0 < i), {w : ℕ → E | w i = x} := by
    ext w
    simp [excursionReturns]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (measurable_pi_apply (X := fun _ : ℕ => E) i) (measurableSet_singleton x)

private theorem observed_measurable (x : E) (bs : List (Set (ℕ → E)))
    (hbs : ∀ B ∈ bs, MeasurableSet B) (D : Set (ℕ → E)) (hD : MeasurableSet D) :
    MeasurableSet (observedExcursionTests x bs D) := by
  induction bs with
  | nil => exact firstExcursionRecord_measurable x hD
  | cons b bs ih =>
    have hm := measurable_generalPathRandomTimeShift (id : (ℕ → E) → ℕ → E)
      (fun i => measurable_pi_apply i) _ (actualPositiveSetHitTime_isStoppingTime {x}) x
    exact (hm (ih (fun B h => hbs B (List.mem_cons_of_mem _ h)))).inter
      (completedRecord_measurable x b (hbs _ List.mem_cons_self))

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem completedRecord_eq (x : E) (B : Set (ℕ → E)) :
    completedRecord x B = firstExcursionRecord x ⁻¹' (B ∩ excursionReturns x) := by
  ext w
  exact and_congr_right (fun _ => (firstExcursionRecord_returns x w).symm)

variable (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)

/-- One use of strong Markov at the true first return. The event testing the
completed excursion is measurable in its stopped past. -/
private theorem completedRecord_restart (B D : Set (ℕ → E)) (hB : MeasurableSet B) (hD : MeasurableSet D) :
    let μ := (canonicalSourceLawFrom K hK x).measure
    μ ((generalPathRandomTimeShift id (actualPositiveSetHitTime {x}) x) ⁻¹' D ∩ completedRecord x B) =
      μ (completedRecord x B) * μ D := by
  let S := finiteSetCanonicalSourceProcess K hK x
  let T := actualPositiveSetHitTime ({x} : Set E)
  have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T := actualPositiveSetHitTime_isStoppingTime _
  have sub : completedRecord x B ⊆ generalPathFiniteStoppedEndpoint S.trajectory T x := by
    intro w hw
    obtain ⟨_, hf⟩ := hw
    cases ht : actualFirstPositiveSetHit {x} w with
    | none => exact (hf (by simp [actualPositiveSetHitTime, ht])).elim
    | some t =>
      have hs := actualFirstPositiveSetHit_spec {x} w
      rw [ht] at hs
      exact Set.mem_iUnion.mpr ⟨t, by simp [T, actualPositiveSetHitTime, ht], hs.2.1⟩
  have h := (stoppingFiber_sum_factorization S T hT (completedRecord x B) (completedRecord_stopped x B hB)
    x D hD).2
  rw [Set.inter_eq_left.mpr sub] at h
  exact h.trans (mul_comm _ _)

/-- The whole excursion record law, giving mass to finite excursions and
also to full infinite paths with no positive return. -/
def rootedExcursionLaw : Measure (ℕ → E) :=
  Measure.map (firstExcursionRecord x) (canonicalSourceLawFrom K hK x).measure

private theorem canonical_excursion_tests (bs : List (Set (ℕ → E))) (hbs : ∀ B ∈ bs, MeasurableSet B)
    (D : Set (ℕ → E)) (hD : MeasurableSet D) :
    let μ := rootedExcursionLaw K hK x
    (canonicalSourceLawFrom K hK x).measure (observedExcursionTests x bs D) =
      (bs.map (fun B => μ (B ∩ excursionReturns x))).prod * μ D := by
  induction bs with
  | nil => simp [observedExcursionTests, rootedExcursionLaw, Measure.map_apply (firstExcursionRecord_measurable x) hD]
  | cons b bs ih =>
    have hb := hbs b List.mem_cons_self
    have htail := fun B h => hbs B (List.mem_cons_of_mem _ h)
    dsimp only [observedExcursionTests, List.map_cons, List.prod_cons]
    rw [completedRecord_restart K hK x b _ hb (observed_measurable x bs htail D hD), ih htail,
      completedRecord_eq, ← Measure.map_apply (firstExcursionRecord_measurable x) (hb.inter (returns_measurable x))]
    exact (mul_assoc _ _ _).symm

/-- The observed excursions have the finite rectangle laws of independent
draws from a common path-valued law, stopped at the first incomplete draw.
Every test on the final observed record is allowed, including one specifying
its entire nonreturning tail. This is on the original source sample space. -/
theorem source_excursion_stopped_iid [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x)
    (bs : List (Set (ℕ → E))) (hbs : ∀ B ∈ bs, MeasurableSet B)
    (D : Set (ℕ → E)) (hD : MeasurableSet D) :
    let μ := rootedExcursionLaw S.transition S.transition_row_sum x
    S.measure (S.trajectory ⁻¹' observedExcursionTests x bs D) =
      (bs.map (fun B => μ (B ∩ excursionReturns x))).prod * μ D := by
  classical
  rw [← Measure.map_apply S.measurable_trajectory (observed_measurable x bs hbs D hD)]
  have hl := sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x
    (by rw [hstart]; funext z; by_cases hz : z = x <;> simp [constructCmPointInitialLaw, hz]) rfl
  rw [hl]
  exact canonical_excursion_tests S.transition S.transition_row_sum x bs hbs D hD

/-- Direct comparison with iid draws. For any finite horizon the reference
coordinates are mutually independent, each has the same whole-record law,
and its rectangle with all earlier draws completed has exactly the observed
original-space probability. -/
theorem source_excursion_product_model [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x) (n : ℕ)
    (B : Fin n → Set (ℕ → E)) (hB : ∀ i, MeasurableSet (B i))
    (D : Set (ℕ → E)) (hD : MeasurableSet D) :
    let μ := rootedExcursionLaw S.transition S.transition_row_sum x
    let P := Measure.infinitePi (fun _ : Fin (n+1) => μ)
    let tests := Fin.snoc (α := fun _ => Set (ℕ → E)) (fun i => B i ∩ excursionReturns x) D
    iIndepFun (fun (i : Fin (n+1)) (w : Fin (n+1) → ℕ → E) => w i) P ∧
    (∀ i : Fin (n+1), P.map (fun w => w i) = μ) ∧
    S.measure (S.trajectory ⁻¹' observedExcursionTests x (List.ofFn B) D) = P (Set.univ.pi tests) := by
  classical
  let μ := rootedExcursionLaw S.transition S.transition_row_sum x
  have := (canonicalSourceLawFrom S.transition S.transition_row_sum x).probability
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (firstExcursionRecord_measurable x).aemeasurable).2 inferInstance
  let tests := Fin.snoc (α := fun _ => Set (ℕ → E)) (fun i => B i ∩ excursionReturns x) D
  have htests (i : Fin (n+1)) : MeasurableSet (tests i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [tests] using hD
    · simpa [tests] using (hB j).inter (returns_measurable x)
  have h := source_excursion_stopped_iid x S hstart (List.ofFn B)
    (fun A h => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact hB i) D hD
  refine ⟨iIndepFun_infinitePi (P := fun _ : Fin (n+1) => μ) (X := fun _ w => w) (fun _ => measurable_id),
    fun i => Measure.infinitePi_map_eval _ i, ?_⟩
  change _ = Measure.infinitePi (fun _ : Fin (n+1) => μ) (Set.univ.pi tests)
  rw [← Finset.coe_univ, Measure.infinitePi_pi _ (fun i _ => htests i), Fin.prod_univ_castSucc]
  simpa [tests, List.map_ofFn, List.prod_ofFn, Function.comp_def, μ] using h

/-- The single-draw completion probability is the actual probability of a
strictly positive return to x under the original chain. -/
theorem source_excursion_completion_probability [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x) :
    (rootedExcursionLaw S.transition S.transition_row_sum x) (excursionReturns x) =
      S.measure {ω | ∃ i : ℕ, 0 < i ∧ S.trajectory ω i = x} := by
  classical
  have he : (firstExcursionRecord x) ⁻¹' excursionReturns x = excursionReturns x := by
    ext w
    rw [Set.mem_preimage, firstExcursionRecord_returns]
    have hit := actualFirstPositiveSetHit_isSome_iff ({x} : Set E) w
    cases h : actualFirstPositiveSetHit {x} w <;>
      simpa [actualPositiveSetHitTime, h, excursionReturns] using hit
  have hl := sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x
    (by rw [hstart]; funext z; by_cases hz : z = x <;> simp [constructCmPointInitialLaw, hz]) rfl
  rw [rootedExcursionLaw, Measure.map_apply (firstExcursionRecord_measurable x) (returns_measurable x), he,
    ← hl, Measure.map_apply S.measurable_trajectory (returns_measurable x)]
  rfl

/-- With a.s. return, the return condition disappears from every factor.
These are the ordinary finite-dimensional iid rectangle probabilities. -/
theorem source_excursion_iid_of_sure_return [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x)
    (hsure : (rootedExcursionLaw S.transition S.transition_row_sum x) (excursionReturns x) = 1)
    (bs : List (Set (ℕ → E))) (hbs : ∀ B ∈ bs, MeasurableSet B)
    (D : Set (ℕ → E)) (hD : MeasurableSet D) :
    let μ := rootedExcursionLaw S.transition S.transition_row_sum x
    S.measure (S.trajectory ⁻¹' observedExcursionTests x bs D) = (bs.map (fun B => μ B)).prod * μ D := by
  let μ := rootedExcursionLaw S.transition S.transition_row_sum x
  have := (canonicalSourceLawFrom S.transition S.transition_row_sum x).probability
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (firstExcursionRecord_measurable x).aemeasurable).2 inferInstance
  have ha : ∀ᵐ w ∂μ, w ∈ excursionReturns x := (mem_ae_iff_prob_eq_one (returns_measurable x)).2 hsure
  have he (B : Set (ℕ → E)) : μ (B ∩ excursionReturns x) = μ B := by
    apply measure_congr
    filter_upwards [ha] with w hw
    simp [hw]
  have h := source_excursion_stopped_iid x S hstart bs hbs D hD
  change _ = (bs.map (fun B => μ (B ∩ excursionReturns x))).prod * μ D at h
  simpa only [he] using h

/-- The probability of exactly n completed excursions. An arbitrary test C
on the final infinite path gives its complete terminal law. -/
theorem source_excursion_terminal_law [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x) (n : ℕ)
    (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    let μ := rootedExcursionLaw S.transition S.transition_row_sum x
    let R := excursionReturns x
    S.measure (S.trajectory ⁻¹' observedExcursionTests x (List.replicate n Set.univ) (C ∩ Rᶜ)) =
      (μ R)^n * μ (C ∩ Rᶜ) ∧
    S.measure (S.trajectory ⁻¹' observedExcursionTests x (List.replicate n Set.univ) Rᶜ) =
      (μ R)^n * (1 - μ R) := by
  let μ := rootedExcursionLaw S.transition S.transition_row_sum x
  have := (canonicalSourceLawFrom S.transition S.transition_row_sum x).probability
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (firstExcursionRecord_measurable x).aemeasurable).2 inferInstance
  have htests : ∀ B ∈ List.replicate n (Set.univ : Set (ℕ → E)), MeasurableSet B := by
    intro B h
    have hb := List.eq_of_mem_replicate h
    simpa only [hb] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set (ℕ → E)))
  have hprod (D : Set (ℕ → E)) (hD : MeasurableSet D) :
      S.measure (S.trajectory ⁻¹' observedExcursionTests x (List.replicate n Set.univ) D) =
        (μ (excursionReturns x))^n * μ D := by
    simpa only [List.map_replicate, List.prod_replicate, Set.univ_inter] using
      source_excursion_stopped_iid x S hstart _ htests D hD
  exact ⟨hprod _ (hC.inter (returns_measurable x).compl), (hprod _ (returns_measurable x).compl).trans
    (congrArg (_ * ·) (prob_compl_eq_one_sub (μ := μ) (returns_measurable x)))⟩

/-- The decomposition, stopped iid record law and geometric stopping boundary
for a chain started at x. The terminal incomplete path is an observable
record. No record after termination occurs in the product formula. -/
theorem source_excursion_renewal_decomposition [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x) :
    let μ := rootedExcursionLaw S.transition S.transition_row_sum x
    let R := excursionReturns x
    (∀ᵐ ω ∂S.measure, hasRootedExcursionDecomposition (S.trajectory ω) x) ∧
    (∀ (bs : List (Set (ℕ → E))), (∀ B ∈ bs, MeasurableSet B) →
      ∀ D : Set (ℕ → E), MeasurableSet D →
        S.measure (S.trajectory ⁻¹' observedExcursionTests x bs D) =
          (bs.map (fun B => μ (B ∩ R))).prod * μ D) ∧
    (∀ n : ℕ, S.measure (S.trajectory ⁻¹' observedExcursionTests x (List.replicate n Set.univ) Rᶜ) =
      (μ R)^n * (1 - μ R)) := by
  exact ⟨markov_rootedExcursion_decomposition S x hstart, source_excursion_stopped_iid x S hstart,
    fun n => (source_excursion_terminal_law x S hstart n Set.univ MeasurableSet.univ).2⟩

end ProSto.Markov
