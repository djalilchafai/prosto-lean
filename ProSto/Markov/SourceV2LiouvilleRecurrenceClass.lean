import ProSto.Markov.SourceCountableRecurrentLiouville
import ProSto.Markov.SourceIrreducibleClassPartition
import ProSto.Markov.FiniteSetTraceStoppedHistory

/-! Liouville property on each recurrence class, without irreducibility.

Source: `ch-markov.tex`, v2 lines 1395–1413 (corrected source v2), example "Application à une
propriété de Liouville": if `f : E → ℝ` is bounded and harmonic for `P`, then `f` is constant on
each recurrence class. Proof as printed: take `x` recurrent and a `CM(E, δ_x, P)`; `M_n = f(X_n)`
is a bounded martingale (th:mark-mart), hence converges a.s. to `M_∞`; for `y` in the recurrence
class of `x`, a.s. the chain visits `y` infinitely often (strong Markov); along the visit times
`T_k` of `y`, `M_∞ = lim M_{T_k} = f(y)` a.s., in particular `M_∞ = f(x)` a.s.; hence `f` is
constant on the class of `x`.

The v1 endpoints (`countable_recurrent_liouville_by_visit_times`, ...) assumed an irreducible
recurrent chain. Here the kernel is arbitrary; the objects are the project's own:
`SourceMarkovProcess`, `sourceStateRecurrent`, `sourceCommunicationClass`,
`sourceIsRecurrenceClass`, `transitionRowMeasure`, and the martingale limit
`(sourceMarkovProcessFiltration S).limitProcess` of `liouville_harmonic_martingale_limit`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Strong-Markov step on the original space: started from `δ_x` with `x` recurrent, every state
`y` of the communication (= recurrence) class of `x` is visited infinitely often almost surely. -/
theorem sourceV2_recurrentClass_infinite_visits (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = fun z => if z = x then 1 else 0)
    (hx : sourceStateRecurrent S.transition S.transition_row_sum x)
    (y : E) (hy : y ∈ sourceCommunicationClass S.transition x) :
    ∀ᵐ ω ∂S.measure, {n : ℕ | S.trajectory ω n = y}.Infinite := by
  let := S.probability
  have hpos : 0 < canonicalReturnProbability S.transition S.transition_row_sum x y := by
    rcases hy with rfl | ⟨hxy, _⟩
    · have h1 : canonicalReturnProbability S.transition S.transition_row_sum x x = 1 := hx
      rw [h1]; norm_num
    · exact (canonicalReturnProbability_pos_iff_leads _ _ x y).2 hxy
  have hc := canonical_recurrent_positiveHit_infiniteVisits_source
    S.transition S.transition_row_sum x y hx hpos
  have hmass : S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet y) = 1 := by
    rw [sourceMarkov_infiniteVisits_probability S S.transition S.transition_row_sum x hstart rfl y]
    exact hc
  have hset := (mem_ae_iff_prob_eq_one
    ((pathInfiniteVisitsSet_measurable y).preimage S.measurable_trajectory)).2 hmass
  filter_upwards [hset] with ω hw
  change (∑' n : ℕ, if S.trajectory ω n = y then (1:ℝ≥0∞) else 0) = ⊤ at hw
  intro hfin
  have he := tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := hfin.toFinset)
    (f := fun n : ℕ => if S.trajectory ω n = y then (1:ℝ≥0∞) else 0)
    (fun n hn => ite_eq_right_iff.mpr (fun hx => (hn (hfin.mem_toFinset.mpr hx)).elim))
  rw [he] at hw
  exact (ne_of_lt (ENNReal.sum_lt_top.mpr (fun n _ => by split <;> simp))) hw

/-- The printed proof on an arbitrary original chain `CM(E, δ_x, P)` with `x` recurrent and no
irreducibility: `M_n = f(X_n)` is a bounded martingale converging a.s. to `M_∞`; for every `y` in
the recurrence class of `x`, a.s. `y` is visited infinitely often, the `k`-th visit times
`T_k = Nat.nth (X · = y)` strictly increase and enumerate the visits, `M_{T_k} → M_∞` and
`M_∞ = f(y)`; in particular `M_∞ = f(x)` a.s.; hence `f(x) = f(y)` on the class of `x`. -/
theorem sourceV2_liouville_recurrentClass_by_visit_times (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = fun z => if z = x then 1 else 0)
    (hx : sourceStateRecurrent S.transition S.transition_row_sum x)
    (f : E → ℝ) (C : ℝ≥0) (hb : ∀ z, ‖f z‖ ≤ C)
    (hh : ∀ z, sourceMarkovTransitionAverage S f z = f z) :
    let M := fun n ω => f (S.trajectory ω n)
    let L := (sourceMarkovProcessFiltration S).limitProcess M S.measure
    Martingale M (sourceMarkovProcessFiltration S) S.measure ∧
      (∀ᵐ ω ∂S.measure, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      (∀ y ∈ sourceCommunicationClass S.transition x, ∀ᵐ ω ∂S.measure,
        let T := Nat.nth (fun n => S.trajectory ω n = y)
        {n : ℕ | S.trajectory ω n = y}.Infinite ∧ StrictMono T ∧
          range T = {n | S.trajectory ω n = y} ∧ (∀ k, S.trajectory ω (T k) = y) ∧
          Tendsto (fun k => M (T k) ω) atTop (𝓝 (L ω)) ∧ L ω = f y) ∧
      (∀ᵐ ω ∂S.measure, L ω = f x) ∧
      ∀ y ∈ sourceCommunicationClass S.transition x, f x = f y := by
  let := S.probability
  let M := fun n ω => f (S.trajectory ω n)
  let L := (sourceMarkovProcessFiltration S).limitProcess M S.measure
  obtain ⟨hm, -, -, hc⟩ := liouville_harmonic_martingale_limit S f C hb hh
  have hs : ∀ y ∈ sourceCommunicationClass S.transition x, ∀ᵐ ω ∂S.measure,
      let T := Nat.nth (fun n => S.trajectory ω n = y)
      {n : ℕ | S.trajectory ω n = y}.Infinite ∧ StrictMono T ∧
        range T = {n | S.trajectory ω n = y} ∧ (∀ k, S.trajectory ω (T k) = y) ∧
        Tendsto (fun k => M (T k) ω) atTop (𝓝 (L ω)) ∧ L ω = f y := by
    intro y hy
    filter_upwards [hc, sourceV2_recurrentClass_infinite_visits S x hstart hx y hy] with ω hw hv
    let T := Nat.nth (fun n => S.trajectory ω n = y)
    have ht : StrictMono T := Nat.nth_strictMono hv
    have hyk : ∀ k, S.trajectory ω (T k) = y := Nat.nth_mem_of_infinite hv
    have hl : Tendsto (fun k => M (T k) ω) atTop (𝓝 (L ω)) := hw.comp ht.tendsto_atTop
    have hf : Tendsto (fun k => M (T k) ω) atTop (𝓝 (f y)) := by
      have heq : (fun k => M (T k) ω) = (fun _ : ℕ => f y) := funext fun k => congrArg f (hyk k)
      rw [heq]
      exact tendsto_const_nhds
    exact ⟨hv, ht, Nat.range_nth_of_infinite hv, hyk, hl, tendsto_nhds_unique hl hf⟩
  have hxx : ∀ᵐ ω ∂S.measure, L ω = f x :=
    (hs x (sourceCommunicationClass_self _ x)).mono fun _ h => h.2.2.2.2.2
  refine ⟨hm, hc, hs, hxx, fun y hy => ?_⟩
  obtain ⟨ω, h1, h2⟩ := (hxx.and (hs y hy)).exists
  exact h1.symm.trans h2.2.2.2.2.2

omit [MeasurableSpace Ω] in
/-- The canonical chain `finiteSetCanonicalSourceProcess K hK z` is a `CM(E, δ_z, K)`. -/
theorem finiteSetCanonicalSourceProcess_initialLaw_dirac
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w = 1) (z : E) :
    (finiteSetCanonicalSourceProcess K hK z).initialLaw = fun w => if w = z then 1 else 0 := by
  funext w
  simp only [finiteSetCanonicalSourceProcess, canonicalSourceLawFrom, canonicalSourceLaw]
  congr

/-- Liouville on each recurrence class (v2 statement, no irreducibility): for an arbitrary
stochastic kernel `K` on a countable space and a bounded `K`-harmonic `f`, `f` is constant on
every recurrence class `C` (a communication class of recurrent states). -/
theorem countable_liouville_recurrent_class
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w = 1)
    (f : E → ℝ) (C : ℝ≥0) (hb : ∀ z, ‖f z‖ ≤ C)
    (hh : ∀ z, (∫ w, f w ∂transitionRowMeasure K z) = f z)
    (R : Set E) (hR : sourceIsRecurrenceClass K hK R) :
    ∀ x ∈ R, ∀ y ∈ R, f x = f y := by
  obtain ⟨z, hz, rfl⟩ := (source_recurrenceClass_criterion_and_closed K hK R).1.1 hR
  let S := finiteSetCanonicalSourceProcess K hK z
  have hfz := (sourceV2_liouville_recurrentClass_by_visit_times S z (finiteSetCanonicalSourceProcess_initialLaw_dirac K hK z) hz f C hb hh).2.2.2.2
  intro x hx y hy
  exact (hfz x hx).symm.trans (hfz y hy)

/-- Pointwise form: if `x` is recurrent and `y` is in the recurrence class of `x`
(i.e. `x` and `y` communicate), then `f x = f y`. -/
theorem countable_liouville_recurrent_class_pointwise
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w = 1)
    (f : E → ℝ) (C : ℝ≥0) (hb : ∀ z, ‖f z‖ ≤ C)
    (hh : ∀ z, (∫ w, f w ∂transitionRowMeasure K z) = f z)
    (x y : E) (hx : sourceStateRecurrent K hK x) (hy : y ∈ sourceCommunicationClass K x) :
    f x = f y :=
  (sourceV2_liouville_recurrentClass_by_visit_times (finiteSetCanonicalSourceProcess K hK x)
    x (finiteSetCanonicalSourceProcess_initialLaw_dirac K hK x) hx f C hb hh).2.2.2.2 y hy

end ProSto.Markov
