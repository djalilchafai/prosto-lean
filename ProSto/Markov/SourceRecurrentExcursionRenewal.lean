import ProSto.Markov.SourceExcursionStoppedIID
import ProSto.Markov.RecurrentReturnEpochStrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-! The recurrent excursion statement and its commented renewal description
in `ch-markov.tex`, lines 816–819, under the law started at the root. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
  [MeasurableSpace Ω]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
private theorem consecutiveReturn_excursion (x : E) (w : ℕ → E) (k a b : ℕ)
    (ha : actualSuccessiveSetReturn {x} k w = some a) (hb : actualSuccessiveSetReturn {x} (k+1) w = some b)
    (hxa : w a = x) (hxb : w b = x) : isRootedExcursion w x a b := by
  have he := actualSuccessiveSetReturn_step ({x} : Set E) k a w ha
  rw [hb] at he
  cases ht : actualFirstPositiveSetHit {x} (fun i => w (a+i)) with
  | none => simp [ht] at he
  | some u =>
    simp only [ht, Option.map_some, Option.some.injEq] at he
    have hs := (actualFirstPositiveSetHit_eq_some_iff {x} (fun i => w (a+i)) u).mp ht
    have hpos := hs.1
    refine ⟨by omega, hxa, hxb, ?_⟩
    intro t hl hr
    have hn := hs.2.2 (t-a) (by omega) (by omega)
    simpa [Nat.add_sub_of_le hl.le] using hn

/-- The actual return epochs are finite simultaneously. Their successive
intervals are genuine rooted excursions; the positive lengths add up to the
epochs on this same full-measure set. -/
theorem recurrent_excursion_epochs (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    ∀ᵐ ω ∂S.measure, let w := S.trajectory ω
      let τ (k : ℕ) := singletonReturnNat x k w
      let D (k : ℕ) := singletonReturnGap x k w
      τ 0 = 0 ∧ StrictMono τ ∧ ∀ k, actualSuccessiveSetReturn {x} k w = some (τ k) ∧
        isRootedExcursion w x (τ k) (τ (k+1)) ∧ 0 < D k ∧ τ k = ∑ j ∈ Finset.range k, D j := by
  have hmap := sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x
    (by rw [hstart]; funext a; by_cases ha : a=x <;> simp [constructCmPointInitialLaw, ha]) rfl
  have hgood := canonical_recurrent_successiveSingletonReturns_finite_ae _ _ x hr
  rw [← hmap] at hgood
  filter_upwards [ae_of_ae_map S.measurable_trajectory.aemeasurable hgood] with ω hω
  let w := S.trajectory ω
  let τ (k : ℕ) := singletonReturnNat x k w
  have ht (k : ℕ) : actualSuccessiveSetReturn {x} k w = some (τ k) ∧ w (τ k) = x := by
    obtain ⟨t, h, hv⟩ := hω k
    change actualSuccessiveSetReturn {x} k w = some (singletonReturnNat x k w) ∧ w (singletonReturnNat x k w) = x
    rw [singletonReturnNat_of_some x k t w h]
    exact ⟨h, hv⟩
  have he (k : ℕ) : isRootedExcursion w x (τ k) (τ (k+1)) :=
    consecutiveReturn_excursion x w k _ _ (ht k).1 (ht (k+1)).1 (ht k).2 (ht (k+1)).2
  refine ⟨singletonReturnNat_zero _ _, strictMono_nat_of_lt_succ (fun k => (he k).1), fun k => ?_⟩
  exact ⟨(ht k).1, he k, Nat.sub_pos_of_lt (he k).1,
    (singletonReturnGap_sum_eq_epoch x w (fun j => ⟨τ j, (ht j).1⟩) k).symm⟩

/-- Under recurrence, every finite rectangle of full excursion records has
the product probability with one common law concentrated on completed
excursions. No restriction on the mean return time is required. -/
theorem recurrent_excursion_iid (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    let μ := rootedExcursionLaw S.transition S.transition_row_sum x
    μ (excursionReturns x) = 1 ∧
    ∀ (bs : List (Set (ℕ → E))), (∀ B ∈ bs, MeasurableSet B) → ∀ D : Set (ℕ → E), MeasurableSet D →
      S.measure (S.trajectory ⁻¹' observedExcursionTests x bs D) = (bs.map (fun B => μ B)).prod * μ D := by
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum x
    (by rw [hstart]; funext a; by_cases ha : a=x <;> simp [constructCmPointInitialLaw, ha]) rfl x
  have hs : (rootedExcursionLaw S.transition S.transition_row_sum x) (excursionReturns x) = 1 :=
    (source_excursion_completion_probability x S hstart).trans (hp.trans hr)
  exact ⟨hs, source_excursion_iid_of_sure_return x S hstart hs⟩

/-- The complete sequence of actual interarrival durations has the infinite
product of their common law, supported on the positive integers. Its partial
sums are the actual successive return times. -/
theorem recurrent_return_renewal (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    let D (k : ℕ) (ω : Ω) := singletonReturnGap x k (S.trajectory ω)
    let ν := S.measure.map (D 0)
    ν {n | 0 < n} = 1 ∧
    S.measure.map (fun ω k => D k ω) = Measure.infinitePi (fun _ : ℕ => ν) ∧
    ∀ᵐ ω ∂S.measure, ∀ k, actualSuccessiveSetReturn {x} k (S.trajectory ω) =
      some (∑ j ∈ Finset.range k, D j ω) := by
  let P := (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
  let := S.probability
  let : IsProbabilityMeasure P := (canonicalSourceLawFrom S.transition S.transition_row_sum x).probability
  have hmap : S.measure.map S.trajectory = P := sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x
    (by rw [hstart]; funext a; by_cases ha : a=x <;> simp [constructCmPointInitialLaw, ha]) rfl
  have hepoch := recurrent_excursion_epochs S x hstart hr
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (S.measure.map (singletonReturnGap x 0 ∘ S.trajectory)) {n | 0 < n} = 1
    rw [Measure.map_apply ((singletonReturnGap_measurable x 0).comp S.measurable_trajectory) (Set.to_countable _).measurableSet]
    rw [← measure_univ (μ := S.measure)]
    apply measure_congr
    filter_upwards [hepoch] with ω hω
    exact propext ⟨fun _ => Set.mem_univ _, fun _ => (hω.2.2 0).2.2.1⟩
  · have hm : Measurable (fun w k => singletonReturnGap x k w) := measurable_pi_iff.mpr (singletonReturnGap_measurable x)
    change S.measure.map ((fun w k => singletonReturnGap x k w) ∘ S.trajectory) =
      Measure.infinitePi (fun _ : ℕ => S.measure.map (singletonReturnGap x 0 ∘ S.trajectory))
    rw [← Measure.map_map hm S.measurable_trajectory, hmap,
      ← Measure.map_map (singletonReturnGap_measurable x 0) S.measurable_trajectory, hmap]
    have hind := singletonReturnGap_iIndepFun S.transition S.transition_row_sum x hr
    have hi := hind.map_fun_eq_infinitePi_map₀' (fun k => (singletonReturnGap_measurable x k).aemeasurable)
    exact hi.trans (congrArg Measure.infinitePi (funext fun k => (singletonReturnGap_identDistrib S.transition S.transition_row_sum x hr k).map_eq))
  · filter_upwards [hepoch] with ω hω k
    exact (hω.2.2 k).1.trans (congrArg some (hω.2.2 k).2.2.2)

end ProSto.Markov
