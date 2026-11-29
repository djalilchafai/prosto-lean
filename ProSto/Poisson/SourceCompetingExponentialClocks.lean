import ProSto.Poisson.ExponentialCompetitionCountableNonempty
import ProSto.Poisson.CompetingExponentialClockIntegral
import ProSto.Poisson.CountableIndependentProductExpectation
import ProSto.Poisson.CountableExponentialClockSectionDensity
import ProSto.Poisson.ExponentialMemorylessnessForward
import ProSto.Poisson.ExponentialFiniteExpectation
import Mathlib.Probability.Distributions.Geometric

/-! Source bindings for the competing exponential clocks of ch-poisson.tex,
remark `horcomp` (lines 1807–1814), the geometric caveat (1820–1824), lemma
`exp-compet` (1826–1844) and its proof (1846–1868).

The printed lemma allows an empty index set `E`; in that case its last
assertion (the infimum is attained at a unique element of `E`) is false.  We
prove a labelled counterexample and the corrected statement for every nonempty
countable `E`.  (The law display is consistent for `E = ∅` under the course's
convention `Exp(0) = δ_∞`, since then `V = inf ∅ = ∞`.)  The source's `Z` (valued in
`E ∪ {∞}`) is the concrete `Option E`-valued map `sourceCompetitionWinner`,
with `none` playing the role of `∞`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

noncomputable section
namespace ProSto.Poisson

/-! ### Two clocks (lines 1827–1833) -/

/-- Lemma `exp-compet`, first display: for independent `U ∼ Exp(λ)` and
`V ∼ Exp(μ)`, `min(U,V) ∼ Exp(λ+μ)` and `P(min(U,V)=U) = λ/(λ+μ)`. -/
theorem source_exp_compet_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U V : Ω → ℝ) (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu)
    (hU : HasLaw U (expMeasure lam) P) (hV : HasLaw V (expMeasure mu) P)
    (hIndep : U ⟂ᵢ[P] V) :
    HasLaw (fun ω => min (U ω) (V ω)) (expMeasure (lam + mu)) P ∧
      P {ω | min (U ω) (V ω) = U ω} = ENNReal.ofReal (lam / (lam + mu)) :=
  ⟨hasLaw_min_of_independent_exponential P U V lam mu hU hV hIndep hlam hmu,
    measure_min_eq_first_of_independent_exponential P U V lam mu hU hV hIndep hlam hmu⟩

/-! ### The source's winner `Z` -/

/-- The source's random variable `Z` on `E ∪ {∞}`: it is `z` when
`V_{z'} > V_z` for every `z' ≠ z`, and `∞` (here `none`) otherwise. -/
def sourceCompetitionWinner {E Ω : Type*} (V : E → Ω → ℝ) (ω : Ω) : Option E := by
  classical
  exact if h : ∃ z, ω ∈ indexedStrictWinnerEvent V z then some h.choose else none

theorem indexedStrictWinnerEvent_unique {E Ω : Type*} (V : E → Ω → ℝ) {ω : Ω} {z z' : E}
    (hz : ω ∈ indexedStrictWinnerEvent V z) (hz' : ω ∈ indexedStrictWinnerEvent V z') :
    z = z' := by
  by_contra hne
  have h1 := hz z' (Ne.symm hne)
  have h2 := hz' z hne
  exact lt_asymm h1 h2

theorem sourceCompetitionWinner_eq_some_iff {E Ω : Type*} (V : E → Ω → ℝ) (ω : Ω) (z : E) :
    sourceCompetitionWinner V ω = some z ↔ ω ∈ indexedStrictWinnerEvent V z := by
  classical
  unfold sourceCompetitionWinner
  split_ifs with h
  · constructor
    · intro hs
      have : h.choose = z := Option.some_injective _ hs
      exact this ▸ h.choose_spec
    · intro hz
      exact congrArg some (indexedStrictWinnerEvent_unique V h.choose_spec hz)
  · simp only [false_iff]
    exact fun hz => h ⟨z, hz⟩

/-- Pointwise: on the strict-winner event of `z`, with `V_z ≥ 0`, the infimum
`V = inf_{z'} V_{z'}` equals `V_z`. -/
theorem indexedClockMinimumReal_eq_of_strict {E Ω : Type*} (V : E → Ω → ℝ) {ω : Ω} {z : E}
    (hz : ω ∈ indexedStrictWinnerEvent V z) (h0 : 0 ≤ V z ω) :
    indexedClockMinimumReal V ω = V z ω := by
  have hinf : indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω) := by
    apply le_antisymm (iInf_le (fun z' => ENNReal.ofReal (V z' ω)) z)
    refine le_iInf fun z' => ?_
    by_cases h : z' = z
    · subst h; exact le_rfl
    · exact ENNReal.ofReal_le_ofReal (hz z' h).le
  unfold indexedClockMinimumReal
  rw [hinf, ENNReal.toReal_ofReal h0]

/-- Proof of `exp-compet`, lines 1847–1850: definition of `Z` and the event
identity `{V ≥ t, Z = z} = {V_z ≥ t, V_{z'} > V_z ∀ z' ≠ z}` (almost surely,
since exponential clocks are almost surely nonnegative). -/
theorem source_exp_compet_winner_event {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rates : E → ℝ) (V : E → Ω → ℝ) (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (z : E) (t : ℝ) :
    (∀ ω, sourceCompetitionWinner V ω = some z ↔ ∀ z', z' ≠ z → V z ω < V z' ω) ∧
    {ω | t ≤ indexedClockMinimumReal V ω ∧ sourceCompetitionWinner V ω = some z} =ᵐ[P]
      {ω | t ≤ V z ω ∧ ∀ z', z' ≠ z → V z ω < V z' ω} := by
  refine ⟨fun ω => sourceCompetitionWinner_eq_some_iff V ω z, ?_⟩
  have h0 := exponential_law_nonnegative_ae P (V z) (rates z) (hLaw z)
  filter_upwards [h0] with ω hω
  apply propext
  rw [sourceCompetitionWinner_eq_some_iff]
  constructor
  · rintro ⟨ht, hs⟩
    exact ⟨(indexedClockMinimumReal_eq_of_strict V hs hω) ▸ ht, hs⟩
  · rintro ⟨ht, hs⟩
    exact ⟨(indexedClockMinimumReal_eq_of_strict V hs hω).symm ▸ ht, hs⟩

/-! ### Footnote (lines 1851–1860) -/

private theorem partial_prod_antitone01 (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Antitone (fun n => ∏ i ∈ Finset.range n, f i) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (hf i).1) (hf n).2

/-- Footnote of the proof: for independent random variables with values in
`[0,1]`, the finite products decrease, the expectation of the finite product
is the product of expectations, and these converge to the expectation of the
infinite product (the decreasing limit). -/
theorem source_exp_compet_footnote_product {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) (h01 : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) :
    (∀ ω, Antitone (fun m => independentProductPartial X m ω)) ∧
    (∀ m, ∫ ω, independentProductPartial X m ω ∂μ = ∏ i ∈ Finset.range m, ∫ ω, X i ω ∂μ) ∧
    Tendsto (fun m => ∫ ω, independentProductPartial X m ω ∂μ) atTop
      (𝓝 (∫ ω, (⨅ m, independentProductPartial X m ω) ∂μ)) ∧
    ∫ ω, (⨅ m, independentProductPartial X m ω) ∂μ =
      ⨅ m, ∏ i ∈ Finset.range m, ∫ ω, X i ω ∂μ := by
  have hX : ∀ i, AEStronglyMeasurable (X i) μ := fun i => (hMeas i).aestronglyMeasurable
  have hlim := independent_bounded_product_expectation μ X hX hMeas hIndep
    (fun i => ae_of_all _ fun ω => (h01 i ω).1) (fun i => ae_of_all _ fun ω => (h01 i ω).2)
  have hfac := independentProductPartial_integral μ X hX hIndep
  have hE : ∀ i, 0 ≤ ∫ ω, X i ω ∂μ ∧ ∫ ω, X i ω ∂μ ≤ 1 := by
    intro i
    refine ⟨integral_nonneg fun ω => (h01 i ω).1, ?_⟩
    have hint : Integrable (X i) μ := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) (hX i)
      exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h01 i ω).1]; exact (h01 i ω).2
    calc ∫ ω, X i ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono hint (integrable_const 1) fun ω => (h01 i ω).2
      _ = 1 := by simp
  refine ⟨fun ω => partial_prod_antitone01 (fun i => X i ω) (fun i => h01 i ω), hfac, ?_, hlim⟩
  simp_rw [hfac]
  rw [hlim]
  exact tendsto_atTop_ciInf (partial_prod_antitone01 _ hE)
    ⟨0, by rintro y ⟨n, rfl⟩; exact Finset.prod_nonneg fun i _ => (hE i).1⟩

/-! ### Joint law (lines 1861–1865) -/

/-- The joint tail of the winning value and winner, for every nonempty
countable index set (reindexing the accepted finite and `ℕ` calculations). -/
theorem source_exp_compet_joint_tail {E Ω : Type*} [Countable E] [Nonempty E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ) (hRates : ∀ z, 0 < rates z) (hSum : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) (z : E) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ V z ω ∧ ∀ z', z' ≠ z → V z ω < V z' ω} =
      ENNReal.ofReal (Real.exp (-(∑' z', rates z') * t) * (rates z / ∑' z', rates z')) := by
  classical
  cases finite_or_infinite E with
  | inl hfin =>
    let _ : Fintype E := Fintype.ofFinite E
    have h := finite_indexedClockWinner_joint_formula P rates V hRates hLaw hIndep z t ht
    simp only [tsum_fintype]
    rw [← h]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, finiteIndexedClockWinnerIndex_eq_some_iff]
    rfl
  | inr hinf =>
    let e := infiniteCountableIndexEquivNat E
    have h := countable_clock_winner_joint_formula P (fun i => rates (e.symm i))
      (fun i => V (e.symm i)) (fun i => hRates _) (hSum.comp_injective e.symm.injective)
      (fun i => hLaw _) (fun i => hMeas _) (hIndep.precomp e.symm.injective) (e z) t ht
    have hts : ∑' i, rates (e.symm i) = ∑' z', rates z' := e.symm.tsum_eq rates
    simp only [Equiv.symm_apply_apply] at h
    rw [hts] at h
    rw [← h]
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => h2 _ ?_⟩
      intro hh; apply hj; rw [← hh]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun z' hz' => ?_⟩
      have := h2 (e z') (e.injective.ne hz')
      simpa using this

/-- The middle expression of the display: the section integral
`∫_t^∞ λ_z e^{-sλ_z} ∏_{z'≠z} P(V_{z'}>s) ds = e^{-tΣλ} λ_z/Σλ`. -/
theorem source_exp_compet_section_integral {E : Type*} [Countable E]
    (rates : E → ℝ) (hRates : ∀ z, 0 < rates z) (hSum : Summable rates) (z : E) (t : ℝ)
    (ht : 0 ≤ t) :
    ∫ s in Ioi t, rates z * Real.exp (-(s * rates z)) *
        ∏' z' : ({z}ᶜ : Set E), (expMeasure (rates z') (Ioi s)).toReal =
      Real.exp (-(∑' z', rates z') * t) * (rates z / ∑' z', rates z') := by
  set L := ∑' z', rates z'
  have hzL : rates z ≤ L := hSum.le_tsum z (fun j _ => (hRates j).le)
  have hL : 0 < L := lt_of_lt_of_le (hRates z) hzL
  have hcompl : HasSum (fun z' : ({z}ᶜ : Set E) => rates z') (L - rates z) := by
    have hs : HasSum (rates ∘ ((↑) : ({z} : Set E) → E)) (rates z) := by
      simpa using hasSum_fintype (rates ∘ ((↑) : ({z} : Set E) → E))
    have := (hs.hasSum_compl_iff (a₂ := L - rates z)).mpr (by
      rw [add_sub_cancel]; exact hSum.hasSum)
    exact this
  have hsec : ∀ s ∈ Ioi t, rates z * Real.exp (-(s * rates z)) *
      ∏' z' : ({z}ᶜ : Set E), (expMeasure (rates z') (Ioi s)).toReal =
      rates z * Real.exp (-L * s) := by
    intro s hs
    have hs0 : 0 ≤ s := ht.trans (le_of_lt hs)
    have hprod : ∏' z' : ({z}ᶜ : Set E), (expMeasure (rates z') (Ioi s)).toReal =
        Real.exp (-((L - rates z) * s)) := by
      have hh : HasSum (fun z' : ({z}ᶜ : Set E) => -(rates z' * s)) (-((L - rates z) * s)) := by
        simpa [neg_mul] using (hcompl.mul_right s).neg
      have hp := hh.rexp
      rw [← hp.tprod_eq]
      congr 1
      funext z'
      rw [ExponentialMemorylessnessForward.expMeasure_tail (hRates _) hs0,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rfl
    rw [hprod, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsec, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -L < 0) t]
  field_simp

/-- Display of lines 1861–1865, both equalities, for the source's `Z`:
`P(V ≥ t, Z = z) = ∫_t^∞ … ds = e^{-tΣλ} λ_z/Σλ`. -/
theorem source_exp_compet_joint_display {E Ω : Type*} [Countable E] [Nonempty E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ) (hRates : ∀ z, 0 < rates z) (hSum : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) (z : E) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ indexedClockMinimumReal V ω ∧ sourceCompetitionWinner V ω = some z} =
      ENNReal.ofReal (∫ s in Ioi t, rates z * Real.exp (-(s * rates z)) *
        ∏' z' : ({z}ᶜ : Set E), (expMeasure (rates z') (Ioi s)).toReal) ∧
    P {ω | t ≤ indexedClockMinimumReal V ω ∧ sourceCompetitionWinner V ω = some z} =
      ENNReal.ofReal (Real.exp (-(∑' z', rates z') * t) * (rates z / ∑' z', rates z')) := by
  have h2 : P {ω | t ≤ indexedClockMinimumReal V ω ∧ sourceCompetitionWinner V ω = some z} =
      ENNReal.ofReal (Real.exp (-(∑' z', rates z') * t) * (rates z / ∑' z', rates z')) := by
    rw [measure_congr (source_exp_compet_winner_event P rates V hLaw z t).2]
    exact source_exp_compet_joint_tail P rates V hRates hSum hLaw hMeas hIndep z t ht
  exact ⟨by rw [h2, source_exp_compet_section_integral rates hRates hSum z t ht], h2⟩

/-! ### Countable family: corrected statement and empty-index counterexample -/

/-- Lemma `exp-compet`, general part (lines 1834–1843), corrected to a
nonempty countable index: law of the infimum, `P(V = V_z)`, almost sure
unique attainment, and the source's winner `Z` is measurable, almost surely in
`E`, and independent of `V`; moreover `P(Z = z) = λ_z/Σλ` (line 1866–1867). -/
theorem source_exp_compet_countable {E Ω : Type*} [Countable E] [Nonempty E]
    [MeasurableSpace Ω] [MeasurableSpace (Option E)] [DiscreteMeasurableSpace (Option E)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ) (hRates : ∀ z, 0 < rates z) (hSum : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    HasLaw (indexedClockMinimumReal V) (expMeasure (∑' z, rates z)) P ∧
    (∀ z, P {ω | indexedClockMinimumReal V ω = V z ω} =
      ENNReal.ofReal (rates z / ∑' z', rates z')) ∧
    (∀ᵐ ω ∂P, ∃! z, ω ∈ indexedStrictWinnerEvent V z ∧
      indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω)) ∧
    Measurable (sourceCompetitionWinner V) ∧
    (∀ᵐ ω ∂P, sourceCompetitionWinner V ω ≠ none) ∧
    (∀ z, P {ω | sourceCompetitionWinner V ω = some z} =
      ENNReal.ofReal (rates z / ∑' z', rates z')) ∧
    IndepFun (indexedClockMinimumReal V) (sourceCompetitionWinner V) P := by
  obtain ⟨hV, hEq, hAtt, W, hWm, hW, hWne, hWi⟩ :=
    exponentialCompetition_countable_nonempty P rates V hRates hSum hLaw hMeas hIndep
  have hZW : sourceCompetitionWinner V = W := by
    funext ω
    cases hw : W ω with
    | some z => exact (sourceCompetitionWinner_eq_some_iff V ω z).mpr ((hW ω z).mp hw)
    | none =>
      cases hz : sourceCompetitionWinner V ω with
      | none => rfl
      | some z =>
        have := (hW ω z).mpr ((sourceCompetitionWinner_eq_some_iff V ω z).mp hz)
        rw [hw] at this; exact absurd this (by simp)
  have hatom : ∀ z, P {ω | sourceCompetitionWinner V ω = some z} =
      ENNReal.ofReal (rates z / ∑' z', rates z') := by
    intro z
    have hj := (source_exp_compet_joint_display P rates V hRates hSum hLaw hMeas hIndep z 0
      le_rfl).2
    simp only [mul_zero, Real.exp_zero, one_mul] at hj
    rw [← hj]
    apply measure_congr
    have hmin0 : ∀ᵐ ω ∂P, 0 ≤ indexedClockMinimumReal V ω :=
      ae_of_all _ fun ω => ENNReal.toReal_nonneg
    filter_upwards [hmin0] with ω hω
    apply propext
    exact ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩
  refine ⟨hV, hEq, hAtt, hZW ▸ hWm, hZW ▸ hWne, hatom, hZW ▸ hWi⟩

/-- Counterexample to the printed attainment clause when `E = ∅` (allowed by
"E au plus dénombrable"): there is no element of `E` at which the infimum is
attained; the infimum is `inf ∅ = ∞` everywhere.  The third conjunct is only a
Mathlib-totalization remark, not source evidence: the real coercion `0` of `∞`
does not have the Mathlib law `expMeasure 0` (the zero measure); under the
course convention `Exp(0) = δ_∞` the law display holds for `E = ∅`. -/
theorem source_exp_compet_empty_counterexample {E Ω : Type*} [IsEmpty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (rates : E → ℝ) (V : E → Ω → ℝ) :
    ¬ (∀ᵐ ω ∂P, ∃ z, ω ∈ indexedStrictWinnerEvent V z ∧
      indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω)) ∧
    (∀ ω, indexedClockMinimumENNReal V ω = ∞) ∧
    ¬ HasLaw (indexedClockMinimumReal V) (expMeasure (∑' z, rates z)) P := by
  refine ⟨?_, fun ω => by simp [indexedClockMinimumENNReal], ?_⟩
  · intro h
    have : ∀ᵐ ω ∂P, False := by
      filter_upwards [h] with ω ⟨z, _⟩
      exact isEmptyElim z
    simpa using (ae_iff.mp this)
  · intro h
    have h0 : expMeasure (∑' z, rates z) = 0 := by
      have : (∑' z, rates z) = 0 := by simp
      rw [this]
      unfold expMeasure gammaMeasure
      have : gammaPDF 1 0 = 0 := by
        funext x; simp [gammaPDF, gammaPDFReal]
      rw [this, withDensity_zero]
    have hmap := h.map_eq
    rw [h0] at hmap
    have huniv := congrArg (fun m : Measure ℝ => m univ) hmap
    simp only [Measure.coe_zero, Pi.zero_apply] at huniv
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable MeasurableSet.univ] at huniv
    simp at huniv

/-! ### Remark `horcomp` (lines 1807–1814) -/

/-- Remark `horcomp`, second item: for a generator row with `Q(x,x) ≠ 0`,
attach to each `y ≠ x` an independent clock `Exp(Q(x,y))`; following the
course's convention that a clock of rate zero never rings (line 1761), only
the states with `Q(x,y) > 0` carry a clock.  The first ringing time `T` has law
`Exp(-Q(x,x))`, the first-ringing state `Y` is almost surely well defined (a
unique winner), is independent of `T`, and `P(Y=y) = -Q(x,y)/Q(x,x)` for all
`y ≠ x`. -/
theorem source_horcomp_row_clocks {E Ω : Type*} [Countable E] [MeasurableSpace Ω]
    [MeasurableSpace (Option E)] [DiscreteMeasurableSpace (Option E)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) (x : E) (hx : Q x x ≠ 0)
    (V : {y : E // y ≠ x ∧ 0 < Q x y} → Ω → ℝ)
    (hLaw : ∀ y, HasLaw (V y) (expMeasure (Q x y)) P) (hMeas : ∀ y, Measurable (V y))
    (hIndep : iIndepFun V P) :
    (∀ᵐ ω ∂P, ∃! y, ω ∈ indexedStrictWinnerEvent V y) ∧
    (∀ᵐ ω ∂P, (sourceCompetitionWinner V ω).map Subtype.val ≠ none) ∧
    HasLaw (indexedClockMinimumReal V) (expMeasure (-Q x x)) P ∧
    IndepFun (indexedClockMinimumReal V) (fun ω => (sourceCompetitionWinner V ω).map Subtype.val) P ∧
    (∀ y, y ≠ x → P {ω | (sourceCompetitionWinner V ω).map Subtype.val = some y} =
      ENNReal.ofReal (-Q x y / Q x x)) := by
  classical
  have hdiag : Q x x < 0 := by
    refine lt_of_le_of_ne ?_ hx
    by_contra! hpos
    have hnon (y : E) : 0 ≤ Q x y := by
      by_cases hy : x = y
      · subst y; exact hpos.le
      · exact hoff x y hy
    have hle := (hrow x).summable.le_tsum x (fun j _ => hnon j)
    rw [(hrow x).tsum_eq] at hle
    linarith
  have hsumI : HasSum (fun y : {y : E // y ≠ x ∧ 0 < Q x y} => Q x y.1) (-Q x x) := by
    have h1 : HasSum (fun y => Q x y - if y = x then Q x x else 0) (0 - Q x x) :=
      (hrow x).sub (hasSum_ite_eq x (Q x x))
    rw [zero_sub] at h1
    have h2 := (hasSum_subtype_iff_indicator (f := Q x) (s := {y | y ≠ x ∧ 0 < Q x y})
      (a := -Q x x)).mpr (by
        convert h1 using 1
        funext y
        by_cases hy : y = x
        · subst hy; simp
        · by_cases hq : 0 < Q x y
          · simp [Set.indicator, hy, hq]
          · have : Q x y = 0 := le_antisymm (not_lt.mp hq) (hoff x y (Ne.symm hy))
            simp [Set.indicator, hy, this])
    exact h2
  have hneI : Nonempty {y : E // y ≠ x ∧ 0 < Q x y} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hsumI.tsum_eq
    rw [tsum_empty] at this
    linarith
  let _ : MeasurableSpace (Option {y : E // y ≠ x ∧ 0 < Q x y}) := ⊤
  have : DiscreteMeasurableSpace (Option {y : E // y ≠ x ∧ 0 < Q x y}) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hR : ∀ y : {y : E // y ≠ x ∧ 0 < Q x y}, 0 < Q x y.1 := fun y => y.2.2
  obtain ⟨hV, -, hAtt, hWm, hWne, hWat, hWi⟩ := source_exp_compet_countable P (fun y : {y : E // y ≠ x ∧ 0 < Q x y} => Q x y.1) V
    hR hsumI.summable hLaw hMeas hIndep
  rw [hsumI.tsum_eq] at hV hWat
  refine ⟨?_, ?_, hV, ?_, ?_⟩
  · filter_upwards [hAtt] with ω ⟨y, hy, huniq⟩
    exact ⟨y, hy.1, fun y' hy' => indexedStrictWinnerEvent_unique V hy' hy.1⟩
  · filter_upwards [hWne] with ω hω
    cases h : sourceCompetitionWinner V ω with
    | none => exact absurd h hω
    | some y => simp
  · exact hWi.comp measurable_id
      (Measurable.of_discrete (f := fun o : Option {y : E // y ≠ x ∧ 0 < Q x y} => o.map Subtype.val))
  · intro y hy
    by_cases hq : 0 < Q x y
    · have hset : {ω | (sourceCompetitionWinner V ω).map Subtype.val = some y} =
          {ω | sourceCompetitionWinner V ω = some ⟨y, hy, hq⟩} := by
        ext ω
        simp only [mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨a, ha, hay⟩ := Option.map_eq_some_iff.mp h
          rw [ha]; congr 1; exact Subtype.ext hay
        · intro h; rw [h]; rfl
      rw [hset, hWat ⟨y, hy, hq⟩]
      congr 1
      field_simp
    · have hzero : Q x y = 0 := le_antisymm (not_lt.mp hq) (hoff x y (Ne.symm hy))
      have hset : {ω | (sourceCompetitionWinner V ω).map Subtype.val = some y} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨a, _, hay⟩ := Option.map_eq_some_iff.mp h
        exact hq (hay ▸ a.2.2)
      rw [hset, hzero]
      simp

/-! ### Geometric clocks (lines 1820–1824) -/

/-- Lemma `exp-compet` fails for geometric laws: two independent
`Geo_{ℕ*}` variables tie with positive probability, so the minimum is not
almost surely attained at a unique index. -/
theorem source_geometric_ties_positive {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p q : unitInterval) (hp : p ≠ 0) (hq : q ≠ 0) (U V : Ω → ℕ)
    (hU : HasLaw U ((geometricMeasure p).map (fun n : ℕ => n + 1)) P)
    (hV : HasLaw V ((geometricMeasure q).map (fun n : ℕ => n + 1)) P)
    (hIndep : U ⟂ᵢ[P] V) :
    0 < P {ω | U ω = V ω} ∧ ¬ (∀ᵐ ω ∂P, U ω ≠ V ω) := by
  have hone : ∀ (r : unitInterval), r ≠ 0 →
      ((geometricMeasure r).map (fun n : ℕ => n + 1)) {1} = ENNReal.ofReal r := by
    intro r hr
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 1)]
    have : (fun n : ℕ => n + 1) ⁻¹' {1} = {0} := by ext n; simp
    rw [this, geometricMeasure_singleton hr]
    simp
  have hU1 : P (U ⁻¹' {1}) = ENNReal.ofReal p := by
    rw [← hone p hp, ← hU.map_eq, Measure.map_apply_of_aemeasurable hU.aemeasurable
      (measurableSet_singleton 1)]
  have hV1 : P (V ⁻¹' {1}) = ENNReal.ofReal q := by
    rw [← hone q hq, ← hV.map_eq, Measure.map_apply_of_aemeasurable hV.aemeasurable
      (measurableSet_singleton 1)]
  have hjoint : P (U ⁻¹' {1} ∩ V ⁻¹' {1}) = ENNReal.ofReal p * ENNReal.ofReal q := by
    rw [hIndep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1)
      (measurableSet_singleton 1), hU1, hV1]
  have hpos : 0 < P (U ⁻¹' {1} ∩ V ⁻¹' {1}) := by
    rw [hjoint]
    have hp' : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
    have hq' : (0 : ℝ) < q := lt_of_le_of_ne q.2.1 (fun h => hq (Subtype.ext h.symm))
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp').ne' (ENNReal.ofReal_pos.mpr hq').ne'
  have hsub : U ⁻¹' {1} ∩ V ⁻¹' {1} ⊆ {ω | U ω = V ω} := by
    rintro ω ⟨h1, h2⟩
    simp only [mem_preimage, mem_singleton_iff] at h1 h2
    simp [h1, h2]
  have hT : 0 < P {ω | U ω = V ω} := lt_of_lt_of_le hpos (measure_mono hsub)
  refine ⟨hT, fun h => ?_⟩
  rw [ae_iff] at h
  simp only [ne_eq, not_not] at h
  exact hT.ne' h

end ProSto.Poisson
