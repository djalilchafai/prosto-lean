import ProSto.Markov.SourceRecurrentExcursionRenewal
import ProSto.Markov.RecurrentPositiveHitInfiniteVisitsSource
import ProSto.Markov.SourceGreenVisitMeans

/-! Visits to a state during recurrent excursions and the two transient
geometric count conventions, `ch-markov.tex`, lines 820–828. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

variable {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
  [MeasurableSpace Ω]

omit [Countable E] in
private theorem excursionVisit_measurable (y : E) : MeasurableSet (excursionReturns y) := by
  rw [show excursionReturns y = firstHitAtYEvent (actualFirstReturn y) y from (actualFirstHitEvent_eq_positiveVisit y).symm]
  exact firstHitAtYEvent_measurable actualFirstReturn y actualFirstReturn_isFirstHitFamily

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
private theorem excursionVisit_subset (x y : E) :
    (firstExcursionRecord x) ⁻¹' excursionReturns y ⊆ excursionReturns y := by
  rintro w ⟨i, hi, hy⟩
  cases ht : actualFirstPositiveSetHit {x} w with
  | none => exact ⟨i, hi, (firstExcursionRecord_at_return x w).2 ht ▸ hy⟩
  | some u =>
    obtain ⟨before, after⟩ := (firstExcursionRecord_at_return x w).1 u ht
    by_cases hu : i ≤ u
    · exact ⟨i, hi, (before i hu).symm.trans hy⟩
    · have hs := (actualFirstPositiveSetHit_eq_some_iff {x} w u).mp ht
      exact ⟨u, hs.1, (show w u = x from hs.2.1).trans ((after i (by omega)).symm.trans hy)⟩

/-- Under the source point-start law, positive hitting probability from a
recurrent root gives probability one of infinitely many actual visits. -/
theorem recurrent_target_totalVisits (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x)
    (hy : 0 < canonicalReturnProbability S.transition S.transition_row_sum x y) :
    S.measure {ω | setVisitCountFrom {y} 0 (S.trajectory ω) = ⊤} = 1 := by
  have hν : S.initialLaw = fun z => if z=x then 1 else 0 := by
    rw [hstart]
    funext a
    by_cases ha : a=x <;> simp [constructCmPointInitialLaw, ha]
  have hp := canonical_recurrent_positiveHit_infiniteVisits_source S.transition S.transition_row_sum x y hr hy
  rw [← sourceMarkov_infiniteVisits_probability S S.transition S.transition_row_sum x hν rfl y] at hp
  have he : {ω | setVisitCountFrom {y} 0 (S.trajectory ω) = ⊤} = S.trajectory ⁻¹' pathInfiniteVisitsSet y := by
    ext ω
    change setVisitCountFrom {y} 0 (S.trajectory ω) = ⊤ ↔ pathVisitCount y (S.trajectory ω) = ⊤
    rw [← (setVisitCount_singleton (S.trajectory ω) y).2.2.2, ENat.toENNReal_eq_top]
  rwa [he]

/-- If a single rooted excursion has positive probability of visiting y,
the probability that its first n independent copies all miss y is (1-q)^n.
The path's native total visit count is infinite almost surely. -/
theorem recurrent_excursion_positiveVisit (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    let μ := rootedExcursionLaw S.transition S.transition_row_sum x
    let A := excursionReturns y
    let q := μ A
    0 < q →
      (∀ n : ℕ, S.measure (S.trajectory ⁻¹' observedExcursionTests x (List.replicate n Aᶜ) Set.univ) = (1-q)^n) ∧
      Tendsto (fun n : ℕ => (1-q)^n) atTop (𝓝 0) ∧
      S.measure {ω | setVisitCountFrom {y} 0 (S.trajectory ω) = ⊤} = 1 := by
  dsimp only
  intro hq
  let P := (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
  let μ := rootedExcursionLaw S.transition S.transition_row_sum x
  let A := excursionReturns y
  let : IsProbabilityMeasure P := (canonicalSourceLawFrom S.transition S.transition_row_sum x).probability
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (firstExcursionRecord_measurable x).aemeasurable).2
    (inferInstanceAs (IsProbabilityMeasure P))
  have hm := excursionVisit_measurable y
  have hcoin (n : ℕ) := (recurrent_excursion_iid S x hstart hr).2 (List.replicate n Aᶜ)
    (fun B h => (List.eq_of_mem_replicate h) ▸ hm.compl) Set.univ MeasurableSet.univ
  have hle : μ A ≤ canonicalReturnProbability S.transition S.transition_row_sum x y := by
    change P.map (firstExcursionRecord x) A ≤ P (firstHitAtYEvent (actualFirstReturn y) y)
    rw [Measure.map_apply (firstExcursionRecord_measurable x) hm, actualFirstHitEvent_eq_positiveVisit]
    exact measure_mono (excursionVisit_subset x y)
  refine ⟨fun n => ?_, ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq.ne'),
    recurrent_target_totalVisits S x y hstart hr (hq.trans_le hle)⟩
  change S.measure _ = (1-μ A)^n
  have hn := hcoin n
  change S.measure _ = (List.map (fun B => μ B) (List.replicate n Aᶜ)).prod * μ Set.univ at hn
  have hcompl : μ Aᶜ = 1 - μ A := prob_compl_eq_one_sub (μ := μ) (show MeasurableSet A from hm)
  simpa only [List.map_replicate, List.prod_replicate, measure_univ, mul_one, hcompl] using hn

/-- Exact probabilities for the number of completed excursions of the
point-start chain, before its terminal nonreturning trajectory. -/
theorem transient_completed_excursions (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x) (hr : sourceStateTransient S.transition S.transition_row_sum x) :
    let ρ := canonicalReturnProbability S.transition S.transition_row_sum x x
    let C (n : ℕ) := S.trajectory ⁻¹' observedExcursionTests x (List.replicate n Set.univ) (excursionReturns x)ᶜ
    (∀ᵐ ω ∂S.measure, setVisitCountFrom {x} 1 (S.trajectory ω) < ⊤) ∧
    (∀ n, S.measure (C n) = ρ^n * (1-ρ)) ∧ ∑' n, S.measure (C n) = 1 := by
  have hν : S.initialLaw = fun z => if z=x then 1 else 0 := by
    rw [hstart]
    funext a
    by_cases ha : a=x <;> simp [constructCmPointInitialLaw, ha]
  have hρ := (source_excursion_completion_probability x S hstart).trans
    (sourceMarkov_positiveHit_probability S _ S.transition_row_sum x hν rfl x)
  dsimp only
  have h (n : ℕ) := (source_excursion_terminal_law x S hstart n Set.univ MeasurableSet.univ).2
  simp only [hρ] at h
  have ha := canonical_afterZero_finite_ae S.transition S.transition_row_sum x hr
  rw [← sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x hν rfl] at ha
  refine ⟨?_, h, ?_⟩
  · filter_upwards [ae_of_ae_map S.measurable_trajectory.aemeasurable ha] with ω hf
    apply lt_top_iff_ne_top.mpr
    intro hinf
    apply hf
    rw [← (setVisitCount_singleton (S.trajectory ω) x).2.2.1, hinf, ENat.toENNReal_top]
  simp_rw [h]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.inv_mul_cancel (tsub_pos_of_lt hr).ne'
    (ENNReal.sub_ne_top ENNReal.one_ne_top)]

/-- The native extended-natural return and total-visit counts have, under
ordinary conditioning at a positive initial atom, the unshifted and shifted
geometric laws. Their difference is the initial visit. -/
theorem transient_native_geometric_counts (S : SourceMarkovProcess Ω E) (x : E)
    (hx : 0 < S.initialLaw x) (hr : sourceStateTransient S.transition S.transition_row_sum x) :
    let Q := sourceInitialCondition S x
    let ρ := canonicalReturnProbability S.transition S.transition_row_sum x x
    let M := geometricMeasure (sourceEscapeParameter ρ)
    let N (a : ℕ) (ω : Ω) := setVisitCountFrom {x} a (S.trajectory ω)
    (∀ᵐ ω ∂Q, N 1 ω < ⊤ ∧ N 0 ω = N 1 ω + 1) ∧
    Q.map (N 1) = M.map (fun n : ℕ => (n : ℕ∞)) ∧
    Q.map (N 0) = M.map (fun n : ℕ => ((n+1 : ℕ) : ℕ∞)) ∧
    (∫⁻ ω, (N 0 ω : ℝ≥0∞) ∂Q) = (1-ρ)⁻¹ ∧ (1-ρ)⁻¹ = kernelGreenPotential S.transition x x := by
  let Q := sourceInitialCondition S x
  let K := S.transition
  let P := (canonicalSourceLawFrom K S.transition_row_sum x).measure
  let M := geometricMeasure (sourceEscapeParameter (canonicalReturnProbability K S.transition_row_sum x x))
  let Z := sourceReturnFailures x ∘ S.trajectory
  let N (a : ℕ) (ω : Ω) := setVisitCountFrom {x} a (S.trajectory ω)
  let : IsProbabilityMeasure P := (canonicalSourceLawFrom K S.transition_row_sum x).probability
  have hmap : Q.map S.trajectory = P := sourceInitialCondition_trajectory_law S x hx
  have hbase : ∀ᵐ p ∂P, p 0 = x := by
    apply (prob_compl_eq_zero_iff ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
    change P {p | p 0 = x} = 1
    simpa [P, countableKernelPower] using canonicalSourceLawFrom_marginal K S.transition_row_sum x 0 x
  have ha : ∀ᵐ p ∂P, pathVisitCountAfterZero x p ≠ ⊤ := canonical_afterZero_finite_ae K S.transition_row_sum x hr
  rw [← hmap] at hbase ha
  have hgood : ∀ᵐ ω ∂Q, N 1 ω = (Z ω : ℕ∞) ∧ N 0 ω = N 1 ω + 1 := by
    filter_upwards [ae_of_ae_map S.measurable_trajectory.aemeasurable hbase,
      ae_of_ae_map S.measurable_trajectory.aemeasurable ha] with ω h₀ hf
    constructor
    · apply ENat.toENNReal_strictMono.injective
      rw [ENat.toENNReal_coe, (setVisitCount_singleton (S.trajectory ω) x).2.2.1]
      exact sourceAfterZeroCount_eq_nat x (S.trajectory ω) hf
    · have he := (setVisitCount_display {x} (S.trajectory ω)).2.2
      simpa [N, Set.indicator, h₀, add_comm] using he
  have hl : Q.map Z = M := by
    rw [show Q.map Z = (Q.map S.trajectory).map (sourceReturnFailures x) from (Measure.map_map
      (sourceReturnFailures_measurable x) S.measurable_trajectory).symm, hmap]
    exact canonical_returnFailures_law K S.transition_row_sum x hr
  have hlift (f : ℕ → ℕ∞) : Q.map (f ∘ Z) = M.map f := by
    rw [← Measure.map_map (measurable_of_countable f) ((sourceReturnFailures_measurable x).comp S.measurable_trajectory), hl]
  have hmean := (source_greenVisit_conditional S x x hx).2
  have hrecip := (canonical_totalVisits_mean K S.transition_row_sum x hr).2
  refine ⟨?_, ?_, ?_, hmean.symm.trans hrecip, hrecip.symm⟩
  · filter_upwards [hgood] with ω hω
    refine ⟨?_, hω.2⟩
    change N 1 ω < ⊤
    rw [hω.1]
    exact WithTop.coe_lt_top _
  · exact (Measure.map_congr (hgood.mono fun _ h => h.1)).trans (hlift (fun n => (n : ℕ∞)))
  · apply Eq.trans (b := Q.map ((fun n : ℕ => ((n+1 : ℕ) : ℕ∞)) ∘ Z)) (Measure.map_congr ?_) (hlift _)
    filter_upwards [hgood] with ω hω
    change N 0 ω = ((Z ω + 1 : ℕ) : ℕ∞)
    rw [hω.2, hω.1, Nat.cast_add, Nat.cast_one]

end ProSto.Markov
