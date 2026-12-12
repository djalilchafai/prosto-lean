import ProSto.Markov.SourceGeneratorMartingaleClauses
import ProSto.Markov.SourceKernelAndChainClassification
import ProSto.Markov.RecurrentPositiveHitInfiniteVisitsSource
import ProSto.Markov.SourceMarkovInitialEventMixture
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Data.Nat.Nth

/-! Countable-state Liouville theorem and the printed visit-time proof,
French Markov lines 1377–1387. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- From an arbitrary initial law, all states are visited infinitely often
on one common full-measure event of an irreducible recurrent source chain. -/
theorem liouville_original_infinite_visits (S : SourceMarkovProcess Ω E)
    (hi : S.IsIrreducible) (hr : S.IsRecurrent) :
    ∀ᵐ ω ∂S.measure, ∀ x, {n : ℕ | S.trajectory ω n = x}.Infinite := by
  let := S.probability
  apply ae_all_iff.mpr
  intro x
  have hreach := (source_chain_kernel_terminology S.transition S.transition_row_sum S rfl).2.2.1.mp hi
  have hprob (z : E) : (canonicalSourceLawFrom S.transition S.transition_row_sum z).measure (pathInfiniteVisitsSet x) = 1 :=
    canonical_recurrent_positiveHit_infiniteVisits_source _ _ z x
      ((sourceStateRecurrent_iff_actual_return _ _ z).2 (hr z))
      ((canonicalReturnProbability_pos_iff_leads _ _ z x).2 (hreach z x))
  have hmass : S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet x) = 1 := by
    rw [sourceMarkov_initial_event_mixture S x _ (pathInfiniteVisitsSet_measurable x)]
    simpa only [hprob,mul_one] using S.initialLaw_sum
  have hset := (mem_ae_iff_prob_eq_one ((pathInfiniteVisitsSet_measurable x).preimage S.measurable_trajectory)).2 hmass
  filter_upwards [hset] with ω hw
  change (∑' n : ℕ, if S.trajectory ω n = x then (1:ℝ≥0∞) else 0) = ⊤ at hw
  intro hfin
  have he := tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := hfin.toFinset)
    (f := fun n : ℕ => if S.trajectory ω n = x then (1:ℝ≥0∞) else 0)
    (fun n hn => ite_eq_right_iff.mpr (fun hx => (hn (hfin.mem_toFinset.mpr hx)).elim))
  rw [he] at hw
  exact (ne_of_lt (ENNReal.sum_lt_top.mpr (fun n _ => by split <;> simp))) hw

/-- For a bounded harmonic f, f(Xₙ) is a bounded martingale and converges
almost surely on the original space to a measurable limit. -/
theorem liouville_harmonic_martingale_limit (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (C : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ C) (hh : ∀ x, sourceMarkovTransitionAverage S f x = f x) :
    let M := fun n ω => f (S.trajectory ω n)
    let F := sourceMarkovProcessFiltration S
    Martingale M F S.measure ∧ (∀ n ω, ‖M n ω‖ ≤ C) ∧
      Measurable (F.limitProcess M S.measure) ∧
      ∀ᵐ ω ∂S.measure, Tendsto (fun n => M n ω) atTop (𝓝 (F.limitProcess M S.measure ω)) := by
  let := S.probability
  let M := fun n ω => f (S.trajectory ω n)
  let F := sourceMarkovProcessFiltration S
  have hme (n : ℕ) : Measurable (M n) :=
    (measurable_of_countable f).comp (sourceMarkovProcess_coordinate_measurable S n)
  have hi (n : ℕ) : Integrable (M n) S.measure :=
    (integrable_const (C : ℝ)).mono' (hme n).aestronglyMeasurable (ae_of_all _ fun ω => hb _)
  have hm : Martingale M F S.measure := (markovGenerator_full_source_theorem S f
    ((generator_marginal_integrability_iff S f).2 hi)).2.2.2.2.1 hh
  have hnorm (n : ℕ) : eLpNorm (M n) 1 S.measure ≤ C := by
    simpa using eLpNorm_le_of_ae_bound (μ := S.measure) (p := 1) (hme n).aestronglyMeasurable (ae_of_all _ fun ω => hb _)
  exact ⟨hm,fun _ _ => hb _,Filtration.stronglyMeasurable_limit_process'.measurable,
    hm.submartingale.ae_tendsto_limitProcess ((iSup_le hnorm).trans_lt ENNReal.coe_lt_top)⟩

/-- The actual nth visit times strictly increase, enumerate all visits and
extract a subsequence converging both to f(x) and to the martingale limit.
Consequently every value of f is equal. -/
theorem countable_recurrent_liouville_by_visit_times (S : SourceMarkovProcess Ω E)
    (hi : S.IsIrreducible) (hr : S.IsRecurrent) (f : E → ℝ) (C : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ C)
    (hh : ∀ x, sourceMarkovTransitionAverage S f x = f x) :
    let M := fun n ω => f (S.trajectory ω n)
    let L := (sourceMarkovProcessFiltration S).limitProcess M S.measure
    (∀ᵐ ω ∂S.measure, ∀ x, let T := Nat.nth (fun n => S.trajectory ω n = x)
      StrictMono T ∧ range T = {n | S.trajectory ω n = x} ∧
        (∀ k, S.trajectory ω (T k) = x) ∧ Tendsto (fun k => M (T k) ω) atTop (𝓝 (L ω)) ∧
          L ω = f x) ∧ ∀ x y, f x = f y := by
  let := S.probability
  let M := fun n ω => f (S.trajectory ω n)
  let L := (sourceMarkovProcessFiltration S).limitProcess M S.measure
  have hc := (liouville_harmonic_martingale_limit S f C hb hh).2.2.2
  have hv := liouville_original_infinite_visits S hi hr
  have hs : ∀ᵐ ω ∂S.measure, ∀ x, let T := Nat.nth (fun n => S.trajectory ω n = x)
      StrictMono T ∧ range T = {n | S.trajectory ω n = x} ∧ (∀ k, S.trajectory ω (T k) = x) ∧
        Tendsto (fun k => M (T k) ω) atTop (𝓝 (L ω)) ∧ L ω = f x := by
    filter_upwards [hc,hv] with ω hw hv
    intro x
    let T := Nat.nth (fun n => S.trajectory ω n = x)
    have ht : StrictMono T := Nat.nth_strictMono (hv x)
    have hx : ∀ k, S.trajectory ω (T k) = x := Nat.nth_mem_of_infinite (hv x)
    have hl : Tendsto (fun k => M (T k) ω) atTop (𝓝 (L ω)) := hw.comp ht.tendsto_atTop
    have hf : Tendsto (fun k => M (T k) ω) atTop (𝓝 (f x)) := by
      have heq : (fun k => M (T k) ω) = (fun _ : ℕ => f x) := funext fun k => congrArg f (hx k)
      rw [heq]
      exact tendsto_const_nhds
    exact ⟨ht,Nat.range_nth_of_infinite (hv x),hx,hl,tendsto_nhds_unique hl hf⟩
  obtain ⟨ω,hw⟩ := hs.exists
  exact ⟨hs,fun x y => (hw x).2.2.2.2.symm.trans (hw y).2.2.2.2⟩

end ProSto.Markov
