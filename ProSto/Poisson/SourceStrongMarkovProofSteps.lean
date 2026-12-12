import ProSto.Poisson.SourceStrongMarkovStoppingExamples
import ProSto.Poisson.SourcePoissonDyadicShiftFactorization
import ProSto.Poisson.PoissonDyadicClippedRange
import ProSto.Poisson.PoissonStoppedCountClippedLimit
import ProSto.Poisson.SourcePoissonStoppedFutureReconstruction

/-!
# Strong Markov property of the PPS: the steps of the printed proof

Source: `ch-poisson.tex`, proof of `strong:markov:pp`, lines 630–704.

Notation: `N* = sourcePoissonStoppedShift E T` (`N_{T+t}-N_T` on `{T<∞}`),
`N_{T+t} = sourcePoissonStoppedFuture E T · t`, `N_T = sourcePoissonStoppedCount E T`,
`T_n = poissonStoppingDyadic T n` (the printed upper dyadic approximation,
with the convention `T_n = ∞` on `{T=∞}`), `F_T` the literal stopping
sigma-algebra `sourcePoissonStoppingSigma`.

The printed formula `T_n = ∑_k (k+1)2^{-n} 1_{T∈[k2^{-n},(k+1)2^{-n})}`
agrees with `poissonStoppingDyadic` on `{T<∞}` but vanishes on `{T=∞}`;
with that literal reading the claim `T ≤ T_n` (and `T_n ↘ T`) fails on a
null exceptional outcome even when `P(T<∞)=1`: a labelled counterexample is
given, together with the corrected statements.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

section Model

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The finite-coordinate vector `(p(t_1),…,p(t_m))` of a path. -/
def sourcePathVec {m : ℕ} (t : Fin m → ℝ≥0) (p : ℝ≥0 → ℕ) : Fin m → ℕ := fun i => p (t i)

theorem measurable_sourcePathVec {m : ℕ} (t : Fin m → ℝ≥0) : Measurable (sourcePathVec t) :=
  Measurable.of_eval fun i => measurable_pi_apply (t i)

/-- First case of the proof, `P(T<∞)=1`: the restriction to `{T<∞}` can be
dropped, `N*` is a `PPS(0,λ)` independent of `F_T` under `P` itself. -/
theorem source_strong_markov_as_finite_case (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (hfin : P {ω | T ω < ∞} = 1) :
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      (P.restrict A).map (sourcePoissonStoppedShift E T) = P A • sourcePoissonProcessLaw rate) ∧
    HasLaw (sourcePoissonStoppedShift E T) (sourcePoissonProcessLaw rate) P ∧
    Indep (MeasurableSpace.comap (sourcePoissonStoppedShift E T) inferInstance)
      (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT) P := by
  have hTm : Measurable T := hT.measurable'
  have hSm : MeasurableSet {ω | T ω < ∞} := measurableSet_lt hTm measurable_const
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | T ω < ∞} := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hSm).mpr hfin
  have hcond : ProbabilityTheory.cond P {ω | T ω < ∞} = P := by
    unfold ProbabilityTheory.cond
    rw [hfin, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem hae]
  have hpos : P {ω | T ω < ∞} ≠ 0 := by rw [hfin]; exact one_ne_zero
  obtain ⟨-, -, -, h2, h3, -, -⟩ := source_strong_markov_theorem P E hE rate hr hlaw hind T hT
  obtain ⟨hl, hi, -⟩ := h3 hpos
  rw [hcond] at hl hi
  refine ⟨fun A hA => ?_, hl, hi⟩
  have hA' : A ∩ {ω | T ω < ∞} =ᵐ[P] A := by
    filter_upwards [hae] with ω hω
    exact ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  have h := h2 A hA
  rwa [Measure.restrict_congr_set hA', measure_congr hA'] at h

/-! ## The dyadic upper approximation -/

/-- The printed formula, read literally in `[0,∞]`. -/
def sourceDyadicLiteral (T : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, (Ico ((k : ℝ≥0∞) / 2^n) (((k : ℝ≥0∞) + 1) / 2^n)).indicator
    (fun _ => ((k : ℝ≥0∞) + 1) / 2^n) (T ω)

theorem source_dyadicTime_coe (n k : ℕ) :
    ((poissonDyadicTime n k : ℝ≥0) : ℝ≥0∞) = (k : ℝ≥0∞) / 2^n := by
  unfold poissonDyadicTime
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
  push_cast
  rfl

omit mΩ in
theorem source_dyadicCell_iff (T : Ω → ℝ≥0∞) (n k : ℕ) (ω : Ω) :
    ω ∈ poissonStoppingDyadicCell T n k ↔
      T ω ∈ Ico ((k : ℝ≥0∞) / 2^n) (((k : ℝ≥0∞) + 1) / 2^n) := by
  have h1 := source_dyadicTime_coe n k
  have h2 := source_dyadicTime_coe n (k+1)
  push_cast at h2
  simp only [poissonStoppingDyadicCell, mem_ofPred_eq, mem_Ico, h1, h2]

omit mΩ in
/-- The printed formula equals the upper dyadic approximation on `{T<∞}`,
and vanishes on `{T=∞}`. -/
theorem source_dyadic_literal_formula (T : Ω → ℝ≥0∞) (n : ℕ) :
    (∀ ω, T ω < ∞ → sourceDyadicLiteral T n ω = poissonStoppingDyadic T n ω) ∧
    (∀ ω, T ω = ∞ → sourceDyadicLiteral T n ω = 0) := by
  constructor
  · intro ω hω
    have hmem : ω ∈ ⋃ k : ℕ, poissonStoppingDyadicCell T n k := by
      rw [poissonStoppingDyadicCell_union]; exact hω
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    unfold sourceDyadicLiteral
    rw [tsum_eq_single k]
    · rw [indicator_of_mem ((source_dyadicCell_iff T n k ω).mp hk),
        poissonStoppingDyadic_on_cell T n k ω hk, source_dyadicTime_coe]
      push_cast; rfl
    · intro j hj
      apply indicator_of_notMem
      intro hjm
      have hj' := (source_dyadicCell_iff T n j ω).mpr hjm
      exact (poissonStoppingDyadicCell_disjoint T n hj).le_bot ⟨hj', hk⟩
  · intro ω hω
    unfold sourceDyadicLiteral
    rw [hω]
    refine tsum_eq_zero_iff.mpr fun k => indicator_of_notMem ?_ _
    intro h
    exact not_top_lt h.2


/-- **Counterexample (false literal claim).** On the canonical clock space
(all hypotheses hold), the stopping time `T = inf{t ≥ 0 : N_t = 1}` satisfies
`P(T<∞)=1`, yet at the null outcome with all waits zero `T = ∞` while the
literal printed `T_n` vanishes: `T ≤ T_n` and `T_n → T` fail there. -/
theorem source_dyadic_literal_counterexample (rate : ℝ) (hr : 0 < rate) :
    let T : (ℕ → ℝ) → ℝ≥0∞ :=
      fun w => sourceHit {s | sourcePoissonIidPath sourceCanonicalWait w s = 1}
    IsStoppingTime (sourcePoissonNaturalFiltration sourceCanonicalWait
      measurable_sourceCanonicalWait) T ∧
    sourcePoissonWaitLaw rate {w | T w < ∞} = 1 ∧
    T sourceZeroWaits = ∞ ∧
    (∀ n, sourceDyadicLiteral T n sourceZeroWaits = 0) ∧
    (∀ n, ¬ T sourceZeroWaits ≤ sourceDyadicLiteral T n sourceZeroWaits) ∧
    ¬ Tendsto (fun n => sourceDyadicLiteral T n sourceZeroWaits) atTop (𝓝 (T sourceZeroWaits)) := by
  intro T
  have := sourcePoissonWaitLaw_isProbability rate hr
  have hst : IsStoppingTime (sourcePoissonNaturalFiltration sourceCanonicalWait
      measurable_sourceCanonicalWait) T :=
    (source_poisson_stopping_examples sourceCanonicalWait measurable_sourceCanonicalWait).1 1
  have hinf : T sourceZeroWaits = ∞ := by
    simp only [T, sourceHit, iInf_eq_top]
    intro s hs
    exfalso
    have h0 : sourcePoissonIidPath sourceCanonicalWait sourceZeroWaits s = 0 :=
      sourceZeroWaits_count _ s.prop
    rw [mem_ofPred_eq, h0] at hs
    exact zero_ne_one hs
  have hlit : ∀ n, sourceDyadicLiteral T n sourceZeroWaits = 0 :=
    fun n => (source_dyadic_literal_formula T n).2 _ hinf
  have hfin : sourcePoissonWaitLaw rate {w | T w < ∞} = 1 := by
    have hae := (source_arrival_hitting_ae (sourcePoissonWaitLaw rate) sourceCanonicalWait rate hr
      (sourcePoissonWaitLaw_coordinate_law rate hr) (sourcePoissonWaitLaw_independent rate hr)).2.1
    have hae' : ∀ᵐ w ∂sourcePoissonWaitLaw rate, T w < ∞ := by
      filter_upwards [hae] with w hw
      simp only [T]
      rw [hw 1]
      exact ENNReal.ofReal_lt_top
    exact (prob_compl_eq_zero_iff (measurableSet_lt hst.measurable' measurable_const)).mp
      (ae_iff.mp hae')
  refine ⟨hst, hfin, hinf, hlit, fun n => ?_, ?_⟩
  · rw [hinf, hlit n]; simp
  · rw [hinf]
    intro h
    have h' : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 ∞) := by
      simpa only [hlit] using h
    exact ENNReal.zero_ne_top (tendsto_nhds_unique tendsto_const_nhds h')

/-- Corrected properties of the upper dyadic approximation `T_n` (with
`T_n=∞` on `{T=∞}`): `T ≤ T_n`, `T_n` is a stopping time with values in
`D_n = {k/2^n}` on `{T<∞}`, `T_n` decreases to `T`, and, by right continuity
(which holds at every outcome of the count construction), `N_{T_n+t} → N_{T+t}`
on `{T<∞}`; finally `N_{T+t}` is measurable. -/
theorem source_dyadic_corrected_properties (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) :
    (∀ n, T ≤ poissonStoppingDyadic T n) ∧
    (∀ n, IsStoppingTime (sourcePoissonNaturalFiltration E hE) (poissonStoppingDyadic T n)) ∧
    (∀ n ω, T ω < ∞ → ∃ k : ℕ, poissonStoppingDyadic T n ω = (k : ℝ≥0∞) / 2^n) ∧
    (∀ ω, Antitone (fun n => poissonStoppingDyadic T n ω)) ∧
    (∀ ω, T ω < ∞ → Tendsto (fun n => (poissonStoppingDyadic T n ω).toNNReal) atTop
      (𝓝 (T ω).toNNReal)) ∧
    (∀ ω, T ω < ∞ → ∀ t : ℝ≥0, Tendsto
      (fun n => sourcePoissonStoppedFuture E (poissonStoppingDyadic T n) ω t) atTop
      (𝓝 (sourcePoissonStoppedFuture E T ω t))) ∧
    Measurable (sourcePoissonStoppedFuture E T) := by
  refine ⟨poissonStoppingDyadic_le T,
    poissonStoppingDyadic_isStoppingTime _ T hT, fun n ω hω => ?_,
    poissonStoppingDyadic_antitone T, poissonStoppingDyadic_tendsto_finite T,
    fun ω hω t => ?_, measurable_sourcePoissonStoppedFuture E hE T hT.measurable'⟩
  · have hmem : ω ∈ ⋃ k : ℕ, poissonStoppingDyadicCell T n k := by
      rw [poissonStoppingDyadicCell_union]; exact hω
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    exact ⟨k+1, by rw [poissonStoppingDyadic_on_cell T n k ω hk, source_dyadicTime_coe]⟩
  · have hn (n : ℕ) : poissonStoppingDyadic T n ω < ∞ :=
      (poissonStoppingDyadic_finite_iff T n ω).mpr hω
    have hlim := poissonStoppingDyadic_tendsto_finite T ω hω
    have hge (n : ℕ) : (T ω).toNNReal ≤ (poissonStoppingDyadic T n ω).toNNReal :=
      ENNReal.toNNReal_mono (hn n).ne (poissonStoppingDyadic_le T n ω)
    have htime : Tendsto (fun n => (poissonStoppingDyadic T n ω).toNNReal + t)
        atTop (𝓝[Ici ((T ω).toNNReal + t)] ((T ω).toNNReal + t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hlim.add_const t, Eventually.of_forall fun n => by
        simpa only [mem_Ici, add_comm] using add_le_add_right (hge n) t⟩
    have hc := (sourcePoissonPath_rightContinuous_all (fun k => E k ω)
      ((T ω).toNNReal + t)).tendsto.comp htime
    have hfut : ∀ n, sourcePoissonStoppedFuture E (poissonStoppingDyadic T n) ω t =
        sourcePoissonPath (fun k => E k ω) ((poissonStoppingDyadic T n ω).toNNReal + t) :=
      fun n => by simp [sourcePoissonStoppedFuture, (hn n).ne, sourcePoissonIidPath]
    have hfut0 : sourcePoissonStoppedFuture E T ω t =
        sourcePoissonPath (fun k => E k ω) ((T ω).toNNReal + t) := by
      simp [sourcePoissonStoppedFuture, hω.ne, sourcePoissonIidPath]
    simp only [hfut, hfut0]
    exact hc

/-- `A ∈ F_T ⊂ F_{T'}` whenever `T ≤ T'` (here `T' = T_n`). -/
theorem source_stoppingSigma_mono (ℱ : Filtration ℝ≥0 mΩ) (S S' : Ω → ℝ≥0∞)
    (hS : IsStoppingTime ℱ S) (hS' : IsStoppingTime ℱ S') (hle : ∀ ω, S ω ≤ S' ω)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma ℱ S hS] A) :
    MeasurableSet[sourcePoissonStoppingSigma ℱ S' hS'] A := by
  refine ⟨hA.1, fun t => ?_⟩
  have he : A ∩ {ω | S' ω ≤ (t : ℝ≥0∞)} =
      (A ∩ {ω | S ω ≤ (t : ℝ≥0∞)}) ∩ {ω | S' ω ≤ (t : ℝ≥0∞)} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.1, (hle ω).trans h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he]
  exact (hA.2 t).inter (hS' t)

/-- Integrals against a restricted law identity. -/
theorem source_setIntegral_of_restricted_law {β : Type*} [MeasurableSpace β]
    (P : Measure Ω) (B : Set Ω) (X : Ω → β) (hX : Measurable X) (L : Measure β)
    (hlaw : (P.restrict B).map X = P B • L) (g : β → ℝ) (hg : Measurable g) :
    ∫ ω in B, g (X ω) ∂P = (P B).toReal * ∫ y, g y ∂L := by
  rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, hlaw, integral_smul_measure,
    smul_eq_mul]

/-- `A ∈ F_T`, bounded `φ : ℕ^m → ℝ` (automatically continuous): by dominated
convergence and right continuity,
`E(1_A φ(N*_{t_1},…)) = lim_n E(1_A φ(N_{T_n+t_1}-N_{T_n},…))` on `{T<∞}`. -/
theorem source_strong_markov_dominated_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A)
    {m : ℕ} (t : Fin m → ℝ≥0) (φ : (Fin m → ℕ) → ℝ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    Continuous φ ∧
    (∀ ω, T ω < ∞ → ∀ s, sourcePoissonStoppedShift E T ω s =
      sourcePoissonStoppedFuture E T ω s - sourcePoissonStoppedCount E T ω) ∧
    Tendsto (fun n => ∫ ω in A ∩ {ω | T ω < ∞},
        φ (sourcePathVec t (sourcePoissonStoppedShift E (poissonStoppingDyadic T n) ω)) ∂P)
      atTop (𝓝 (∫ ω in A ∩ {ω | T ω < ∞},
        φ (sourcePathVec t (sourcePoissonStoppedShift E T ω)) ∂P)) := by
  refine ⟨continuous_of_discreteTopology, fun _ _ _ => rfl, ?_⟩
  have hTm : Measurable T := hT.measurable'
  have hH : MeasurableSet (A ∩ {ω | T ω < ∞}) := hA.1.inter (measurableSet_lt hTm measurable_const)
  have hφ : Measurable φ := measurable_of_countable φ
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_)
    (integrable_const C) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · exact (hφ.comp ((measurable_sourcePathVec t).comp (measurable_sourcePoissonStoppedShift E hE _
      (poissonStoppingDyadic_isStoppingTime _ T hT n).measurable'))).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using hC _
  · filter_upwards [ae_restrict_mem hH] with ω hω
    have hv : Tendsto (fun n => sourcePathVec t
        (sourcePoissonStoppedShift E (poissonStoppingDyadic T n) ω)) atTop
        (𝓝 (sourcePathVec t (sourcePoissonStoppedShift E T ω))) :=
      tendsto_pi_nhds.mpr fun i => sourcePoisson_stopped_shift_dyadic_tendsto E T ω hω.2 (t i)
    exact (continuous_of_discreteTopology (f := φ)).continuousAt.tendsto.comp hv

theorem measurable_sourcePoissonIidShift (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (s : ℝ≥0) :
    Measurable (sourcePoissonIidShift E s) :=
  (measurable_sourcePoissonShiftedPath s).comp (measurable_pi_iff.mpr hE)

/-- The displayed chain: on each dyadic cell `A∩{T_n=r}` (an `F_r` event),
`N*` at `T_n` is the deterministic shift at `r`; the conditional expectation
of `φ(N_{r+t_1}-N_r,…)` given `F_r` is the constant `E φ(N_{t_1},…)` (weak
Markov property); hence each cell contributes `P(A∩{T_n=r}) E φ(N_{t_1},…)`,
and in total `E(1_{A∩{T<∞}} φ(N*^{(n)})) = P(A∩{T<∞}) E φ(N_{t_1},…)`. -/
theorem source_strong_markov_dyadic_chain (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A)
    (n : ℕ) {m : ℕ} (t : Fin m → ℝ≥0) (φ : (Fin m → ℕ) → ℝ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    (∀ k : ℕ, MeasurableSet[sourcePoissonNaturalFiltration E hE (poissonDyadicTime n (k+1))]
        (A ∩ poissonStoppingDyadicCell T n k) ∧
      ∀ ω ∈ A ∩ poissonStoppingDyadicCell T n k,
        poissonStoppingDyadic T n ω = (poissonDyadicTime n (k+1) : ℝ≥0∞) ∧
        sourcePoissonStoppedShift E (poissonStoppingDyadic T n) ω =
          sourcePoissonIidShift E (poissonDyadicTime n (k+1)) ω) ∧
    (∀ r : ℝ≥0, P[(fun ω => φ (sourcePathVec t (sourcePoissonIidShift E r ω))) |
        sourcePoissonNaturalFiltration E hE r] =ᵐ[P]
        fun _ => ∫ ω, φ (sourcePathVec t (sourcePoissonIidPath E ω)) ∂P) ∧
    (∀ (r : ℝ≥0) (B : Set Ω), MeasurableSet[sourcePoissonNaturalFiltration E hE r] B →
      ∫ ω in B, φ (sourcePathVec t (sourcePoissonIidShift E r ω)) ∂P =
        ∫ ω in B, (P[(fun ω => φ (sourcePathVec t (sourcePoissonIidShift E r ω))) |
          sourcePoissonNaturalFiltration E hE r]) ω ∂P ∧
      ∫ ω in B, φ (sourcePathVec t (sourcePoissonIidShift E r ω)) ∂P =
        (P B).toReal * ∫ ω, φ (sourcePathVec t (sourcePoissonIidPath E ω)) ∂P) ∧
    ∫ ω in A ∩ {ω | T ω < ∞},
        φ (sourcePathVec t (sourcePoissonStoppedShift E (poissonStoppingDyadic T n) ω)) ∂P =
      (P (A ∩ {ω | T ω < ∞})).toReal * ∫ ω, φ (sourcePathVec t (sourcePoissonIidPath E ω)) ∂P := by
  have hφ : Measurable φ := measurable_of_countable φ
  have hg : Measurable (fun p => φ (sourcePathVec t p)) := hφ.comp (measurable_sourcePathVec t)
  have hpath := sourcePoisson_iid_path_law P E hE rate hr hlaw hind
  have hlawint : ∫ p, φ (sourcePathVec t p) ∂(sourcePoissonProcessLaw rate) =
      ∫ ω, φ (sourcePathVec t (sourcePoissonIidPath E ω)) ∂P := by
    rw [← hpath.map_eq, integral_map hpath.aemeasurable hg.aestronglyMeasurable]
  have hint (r : ℝ≥0) : Integrable (fun ω => φ (sourcePathVec t (sourcePoissonIidShift E r ω))) P :=
    Integrable.of_bound (hg.comp (measurable_sourcePoissonIidShift E hE r)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hC _)
  have hcond (r : ℝ≥0) : P[(fun ω => φ (sourcePathVec t (sourcePoissonIidShift E r ω))) |
      sourcePoissonNaturalFiltration E hE r] =ᵐ[P]
      fun _ => ∫ ω, φ (sourcePathVec t (sourcePoissonIidPath E ω)) ∂P := by
    have hm1 : MeasurableSpace.comap (sourcePoissonIidShift E r) inferInstance ≤ mΩ :=
      (measurable_sourcePoissonIidShift E hE r).comap_le
    have h := condExp_indep_eq hm1 (sourcePoissonIidPastSigma_le E hE r)
      (hg.comp (comap_measurable _)).stronglyMeasurable
      (sourcePoisson_iid_shifted_independent_naturalPast P E hE rate hr hlaw hind r)
    have hshift := sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind r
    have hE' : ∫ ω, φ (sourcePathVec t (sourcePoissonIidShift E r ω)) ∂P =
        ∫ ω, φ (sourcePathVec t (sourcePoissonIidPath E ω)) ∂P := by
      rw [← hlawint, ← hshift.map_eq, integral_map hshift.aemeasurable hg.aestronglyMeasurable]
    rw [← hE']
    exact h
  refine ⟨fun k => ⟨poissonStoppingDyadicCell_past _ T hT A hA n k, fun ω hω => ?_⟩,
    hcond, fun r B hB => ⟨?_, ?_⟩, ?_⟩
  · have h1 := poissonStoppingDyadic_on_cell T n k ω hω.2
    exact ⟨h1, sourcePoissonStoppedShift_at_finite_value E _ ω _ h1⟩
  · exact (setIntegral_condExp (sourcePoissonIidPastSigma_le E hE r) (hint r) hB).symm
  · rw [source_setIntegral_of_restricted_law P B _ (measurable_sourcePoissonIidShift E hE r) _
      (sourcePoisson_weak_restricted_shift P E hE rate hr hlaw hind r B hB) _ hg, hlawint]
  · rw [source_setIntegral_of_restricted_law P _ _ (measurable_sourcePoissonStoppedShift E hE _
      (poissonStoppingDyadic_isStoppingTime _ T hT n).measurable') _
      (sourcePoisson_dyadic_shift_factorization P E hE rate hr hlaw hind T hT A hA n) _ hg, hlawint]


/-! ## Identification of `N*`, jump times, measurability of `N_T` -/

/-- A fixed countable dense subset of `ℝ≥0`. -/
def sourceDenseNNReal : Set ℝ≥0 := Classical.choose (TopologicalSpace.exists_countable_dense ℝ≥0)

theorem sourceDenseNNReal_countable : sourceDenseNNReal.Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense ℝ≥0)).1

theorem sourceDenseNNReal_dense : Dense sourceDenseNNReal :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense ℝ≥0)).2

/-- `k`-th jump time of a path read on the dense countable set:
`inf{d ∈ D : f(d) ≥ k}`, a measurable function of the path for the cylinder
sigma-algebra. -/
def sourcePathJumpTime (k : ℕ) (f : ℝ≥0 → ℕ) : ℝ :=
  (⨅ d ∈ sourceDenseNNReal, if k ≤ f d then (d : ℝ≥0∞) else ⊤).toReal

theorem measurable_sourcePathJumpTime (k : ℕ) : Measurable (sourcePathJumpTime k) := by
  unfold sourcePathJumpTime
  refine Measurable.ennreal_toReal ?_
  refine Measurable.biInf _ sourceDenseNNReal_countable fun d _ => ?_
  exact Measurable.ite ((measurable_pi_apply d) measurableSet_Ici) measurable_const measurable_const

theorem measurable_sourcePathJumpTimes :
    Measurable (fun f : ℝ≥0 → ℕ => fun k => sourcePathJumpTime k f) :=
  measurable_pi_iff.mpr measurable_sourcePathJumpTime

/-- On a regular clock path the jump times read on `D` are the arrival times. -/
theorem sourcePathJumpTime_path {w : ℕ → ℝ} (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (k : ℕ) :
    sourcePathJumpTime k (sourcePoissonPath w) = sourcePoissonArrival w k := by
  have hk0 : 0 ≤ sourcePoissonArrival w k := by
    have h := (sourcePoissonArrival_strictMono w hp).monotone (Nat.zero_le k)
    simpa [sourcePoissonArrival] using h
  set a : ℝ≥0 := (sourcePoissonArrival w k).toNNReal with ha
  have haR : (a : ℝ) = sourcePoissonArrival w k := Real.coe_toNNReal _ hk0
  have hiff : ∀ d : ℝ≥0, k ≤ sourcePoissonPath w d ↔ a ≤ d := by
    intro d
    rw [← NNReal.coe_le_coe, haR]
    exact (source_arrival_le_iff_count hp hu d d.prop k).symm
  have hinf : (⨅ d ∈ sourceDenseNNReal, if k ≤ sourcePoissonPath w d then (d : ℝ≥0∞) else ⊤) =
      (a : ℝ≥0∞) := by
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨d, hdD, hd⟩ := sourceDenseNNReal_dense.exists_between
        (lt_add_of_pos_right a hε)
      refine (biInf_le (fun d => if k ≤ sourcePoissonPath w d then (d : ℝ≥0∞) else ⊤) hdD).trans ?_
      rw [ite_eq_left ((hiff d).mpr hd.1.le)]
      exact_mod_cast hd.2.le
    · refine le_iInf₂ fun d _ => ?_
      split_ifs with h
      · exact_mod_cast (hiff d).mp h
      · exact le_top
  unfold sourcePathJumpTime
  rw [hinf, ENNReal.coe_toReal, haR]

/-- Steps "`N*` independent of `F_T`, same finite-dimensional laws as `N`,
paths inherited (from `0`, piecewise constant, càdlàg, unit jumps), hence the
jump times of `N*` and of `N` have the same law". -/
theorem source_strong_markov_post_stopping_identification (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) :
    (∀ (A : Set Ω), MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      ∀ {m : ℕ} (t : Fin m → ℝ≥0) (φ : (Fin m → ℕ) → ℝ),
      ∫ ω in A ∩ {ω | T ω < ∞}, φ (sourcePathVec t (sourcePoissonStoppedShift E T ω)) ∂P =
        (P (A ∩ {ω | T ω < ∞})).toReal * ∫ ω, φ (sourcePathVec t (sourcePoissonIidPath E ω)) ∂P) ∧
    (P {ω | T ω < ∞} ≠ 0 → ∀ {m : ℕ} (t : Fin m → ℝ≥0),
      (ProbabilityTheory.cond P {ω | T ω < ∞}).map
          (fun ω => sourcePathVec t (sourcePoissonStoppedShift E T ω)) =
        P.map (fun ω => sourcePathVec t (sourcePoissonIidPath E ω))) ∧
    (∀ᵐ ω ∂P, T ω < ∞ →
      sourcePoissonStoppedShift E T ω 0 = 0 ∧ Monotone (sourcePoissonStoppedShift E T ω) ∧
      SourceRightLocConst (sourcePoissonStoppedShift E T ω) ∧
      StrictMono (sourcePoissonArrival (sourcePoissonStoppedResidual E T ω)) ∧
      (∀ n, sourcePoissonCount (sourcePoissonStoppedResidual E T ω)
        (sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) n) = n) ∧
      (∀ (s : ℝ≥0) (n : ℕ), sourcePoissonStoppedShift E T ω s = n ↔
        sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) n ≤ s ∧
          (s : ℝ) < sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) (n+1))) ∧
    (P {ω | T ω < ∞} ≠ 0 →
      (ProbabilityTheory.cond P {ω | T ω < ∞}).map
          (fun ω k => sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) k) =
        P.map (fun ω k => sourcePoissonArrival (fun i => E i ω) k)) := by
  have hTm : Measurable T := hT.measurable'
  have hSm : MeasurableSet {ω | T ω < ∞} := measurableSet_lt hTm measurable_const
  have hsh : Measurable (sourcePoissonStoppedShift E T) := measurable_sourcePoissonStoppedShift E hE T hTm
  have hpath := sourcePoisson_iid_path_law P E hE rate hr hlaw hind
  have hNm : Measurable (sourcePoissonIidPath E) :=
    measurable_sourcePoissonPath.comp (measurable_pi_iff.mpr hE)
  obtain ⟨-, -, -, h2, h3, -, -⟩ := source_strong_markov_theorem P E hE rate hr hlaw hind T hT
  have hres := sourcePoisson_stopped_residual_path_ae P E rate hr hlaw hind T
  have hstruct : ∀ᵐ ω ∂P, T ω < ∞ →
      sourcePoissonStoppedShift E T ω 0 = 0 ∧ Monotone (sourcePoissonStoppedShift E T ω) ∧
      SourceRightLocConst (sourcePoissonStoppedShift E T ω) ∧
      StrictMono (sourcePoissonArrival (sourcePoissonStoppedResidual E T ω)) ∧
      (∀ n, sourcePoissonCount (sourcePoissonStoppedResidual E T ω)
        (sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) n) = n) ∧
      (∀ (s : ℝ≥0) (n : ℕ), sourcePoissonStoppedShift E T ω s = n ↔
        sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) n ≤ s ∧
          (s : ℝ) < sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) (n+1)) := by
    filter_upwards [hres] with ω hω hfin
    obtain ⟨hp, hu, heq⟩ := hω hfin
    rw [heq]
    refine ⟨?_, fun a b hab => ?_, ?_, sourcePoissonArrival_strictMono _ hp,
      sourcePoissonCount_at_arrival _ hp hu,
      fun s n => sourcePoissonCount_eq_iff_bracket _ s s.prop hp hu n⟩
    · exact sourcePoissonCount_zero _ hp hu
    · exact sourcePoissonCount_mono _ a b a.prop (by exact_mod_cast hab) hp hu
    · have h := sourceIidPath_rightLocConst (fun i ω' => sourcePoissonStoppedResidual E T ω' i) ω
      exact h
  refine ⟨fun A hA m t φ => ?_, fun hpos m t => ?_, hstruct, fun hpos => ?_⟩
  · have hg : Measurable (fun p => φ (sourcePathVec t p)) :=
      (measurable_of_countable φ).comp (measurable_sourcePathVec t)
    rw [source_setIntegral_of_restricted_law P _ _ hsh _ (h2 A hA) _ hg,
      ← hpath.map_eq, integral_map hpath.aemeasurable hg.aestronglyMeasurable]
  · have hl := (h3 hpos).1
    change (ProbabilityTheory.cond P {ω | T ω < ∞}).map
        (sourcePathVec t ∘ sourcePoissonStoppedShift E T) = P.map (sourcePathVec t ∘ sourcePoissonIidPath E)
    rw [← Measure.map_map (measurable_sourcePathVec t) hsh, hl.map_eq, ← hpath.map_eq,
      Measure.map_map (measurable_sourcePathVec t) hNm]
  · have hl := (h3 hpos).1
    have hae1 : (fun ω k => sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) k)
        =ᵐ[ProbabilityTheory.cond P {ω | T ω < ∞}]
        (fun ω k => sourcePathJumpTime k (sourcePoissonStoppedShift E T ω)) := by
      have hc : ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | T ω < ∞}), T ω < ∞ →
          (∀ i, 0 < sourcePoissonStoppedResidual E T ω i) ∧
          (∀ x : ℝ, ∃ n, x < sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) n) ∧
          sourcePoissonStoppedShift E T ω = sourcePoissonPath (sourcePoissonStoppedResidual E T ω) :=
        cond_absolutelyContinuous.ae_le hres
      filter_upwards [hc, ae_cond_mem hSm] with ω hω hfin
      obtain ⟨hp, hu, heq⟩ := hω hfin
      funext k
      rw [heq, sourcePathJumpTime_path hp hu]
    have hae2 : (fun ω k => sourcePoissonArrival (fun i => E i ω) k) =ᵐ[P]
        (fun ω k => sourcePathJumpTime k (sourcePoissonIidPath E ω)) := by
      filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
      funext k
      rw [sourcePoissonIidPath, sourcePathJumpTime_path hω.1 hω.2]
    rw [Measure.map_congr hae1, Measure.map_congr hae2]
    change (ProbabilityTheory.cond P {ω | T ω < ∞}).map
        ((fun f k => sourcePathJumpTime k f) ∘ sourcePoissonStoppedShift E T) =
      P.map ((fun f k => sourcePathJumpTime k f) ∘ sourcePoissonIidPath E)
    rw [← Measure.map_map measurable_sourcePathJumpTimes hsh, hl.map_eq, ← hpath.map_eq,
      Measure.map_map measurable_sourcePathJumpTimes hNm]

/-- Pathwise event identity behind the reduction to finite-dimensional laws:
for a regular clock and `t_1 ≤ ⋯ ≤ t_{n+1}`,
`{T_1≤t_1,…,T_n≤t_n, T_{n+1}>t_{n+1}} = {N_{t_i} ≥ i (1≤i≤n), N_{t_{n+1}} = n}`. -/
theorem source_jump_event_identity {w : ℕ → ℝ} (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (n : ℕ) (t : ℕ → ℝ≥0) (ht : Monotone t) :
    ((∀ i, 1 ≤ i → i ≤ n → sourcePoissonArrival w i ≤ t i) ∧
        (t (n+1) : ℝ) < sourcePoissonArrival w (n+1)) ↔
      ((∀ i, 1 ≤ i → i ≤ n → i ≤ sourcePoissonPath w (t i)) ∧
        sourcePoissonPath w (t (n+1)) = n) := by
  have hle : ∀ i, sourcePoissonArrival w i ≤ t i ↔ i ≤ sourcePoissonPath w (t i) :=
    fun i => source_arrival_le_iff_count hp hu (t i) (t i).prop i
  have hlast : (t (n+1) : ℝ) < sourcePoissonArrival w (n+1) ↔ sourcePoissonPath w (t (n+1)) ≤ n := by
    rw [← not_le, source_arrival_le_iff_count hp hu (t (n+1)) (t (n+1)).prop (n+1)]
    change ¬ (n + 1 ≤ sourcePoissonCount w (t (n+1))) ↔ sourcePoissonCount w (t (n+1)) ≤ n
    omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi hin => (hle i).mp (h1 i hi hin), le_antisymm (hlast.mp h2) ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]; exact Nat.zero_le _
    · have hnn := (hle n).mp (h1 n hn le_rfl)
      exact hnn.trans (sourcePoissonCount_mono w _ _ (t n).prop
        (by exact_mod_cast ht (Nat.le_succ n)) hp hu)
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi hin => (hle i).mpr (h1 i hi hin), hlast.mpr h2.le⟩

/-- The event identity for the jump times `T*_n` of `N*`, almost surely on `{T<∞}`. -/
theorem source_strong_markov_jump_event_identity (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (T : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, T ω < ∞ → ∀ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t →
      (((∀ i, 1 ≤ i → i ≤ n → sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) i ≤ t i) ∧
          (t (n+1) : ℝ) < sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) (n+1)) ↔
        ((∀ i, 1 ≤ i → i ≤ n → i ≤ sourcePoissonStoppedShift E T ω (t i)) ∧
          sourcePoissonStoppedShift E T ω (t (n+1)) = n)) := by
  filter_upwards [sourcePoisson_stopped_residual_path_ae P E rate hr hlaw hind T] with ω hω hfin n t ht
  obtain ⟨hp, hu, heq⟩ := hω hfin
  rw [heq]
  exact source_jump_event_identity hp hu n t ht

/-- General stopping time (possibly infinite): the same argument with `A`
replaced by `A ∩ {T<∞}`. -/
theorem source_strong_markov_infinite_case (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) :
    (∀ (A : Set Ω), MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT]
        (A ∩ {ω | T ω < ∞}) ∧
      (P.restrict (A ∩ {ω | T ω < ∞})).map (sourcePoissonStoppedShift E T) =
        P (A ∩ {ω | T ω < ∞}) • sourcePoissonProcessLaw rate) ∧
    (P {ω | T ω < ∞} ≠ 0 →
      HasLaw (sourcePoissonStoppedShift E T) (sourcePoissonProcessLaw rate)
        (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
      Indep (MeasurableSpace.comap (sourcePoissonStoppedShift E T) inferInstance)
        (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)
        (ProbabilityTheory.cond P {ω | T ω < ∞})) := by
  obtain ⟨-, -, -, h2, h3, -, -⟩ := source_strong_markov_theorem P E hE rate hr hlaw hind T hT
  have hTm : Measurable T := hT.measurable'
  have hfinF : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT]
      {ω | T ω < ∞} := by
    refine ⟨measurableSet_lt hTm measurable_const, fun t => ?_⟩
    have he : {ω | T ω < ∞} ∩ {ω | T ω ≤ (t : ℝ≥0∞)} = {ω | T ω ≤ (t : ℝ≥0∞)} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun h => h.trans_lt ENNReal.coe_lt_top
    rw [he]; exact hT t
  exact ⟨fun A hA => ⟨hA.inter hfinF, h2 A hA⟩, fun hpos => ⟨(h3 hpos).1, (h3 hpos).2.1⟩⟩

/-- `F_T`-measurability of `N_T`: for all `m,t`,
`{N_T ≤ m} ∩ {T ≤ t} = {N_{T∧t} ≤ m} ∩ {T ≤ t} ∈ F_t`, via the decreasing
discrete finite stopping times `T_n ∧ t` with values in `[0,t]` and right
continuity of `N`. -/
theorem source_strong_markov_count_measurability
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) :
    (∀ (m : ℕ) (t : ℝ≥0), {ω | sourcePoissonStoppedCount E T ω ≤ m} ∩ {ω | T ω ≤ (t : ℝ≥0∞)} =
      {ω | sourcePoissonIidPath E ω (min (T ω) (t : ℝ≥0∞)).toNNReal ≤ m} ∩
        {ω | T ω ≤ (t : ℝ≥0∞)}) ∧
    (∀ (m : ℕ) (t : ℝ≥0), MeasurableSet[sourcePoissonNaturalFiltration E hE t]
      ({ω | sourcePoissonStoppedCount E T ω ≤ m} ∩ {ω | T ω ≤ (t : ℝ≥0∞)})) ∧
    (∀ (t : ℝ≥0) (n : ℕ),
      IsStoppingTime (sourcePoissonNaturalFiltration E hE)
        (fun ω => min (poissonStoppingDyadic T n ω) (t : ℝ≥0∞)) ∧
      (∀ ω, min (poissonStoppingDyadic T n ω) (t : ℝ≥0∞) ≤ t) ∧
      (Set.range (fun ω => min (poissonStoppingDyadic T n ω) (t : ℝ≥0∞))).Countable) ∧
    (∀ (t : ℝ≥0) ω, Antitone (fun n => min (poissonStoppingDyadic T n ω) (t : ℝ≥0∞))) ∧
    (∀ (t : ℝ≥0) ω, Tendsto (fun n => poissonStoppedCountApprox E T t n ω) atTop
      (𝓝 (if T ω ≤ (t : ℝ≥0∞) then sourcePoissonStoppedCount E T ω else 0))) ∧
    Measurable[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT]
      (sourcePoissonStoppedCount E T) := by
  have hset : ∀ (m : ℕ) (t : ℝ≥0), {ω | sourcePoissonStoppedCount E T ω ≤ m} ∩
      {ω | T ω ≤ (t : ℝ≥0∞)} =
      {ω | sourcePoissonIidPath E ω (min (T ω) (t : ℝ≥0∞)).toNNReal ≤ m} ∩
        {ω | T ω ≤ (t : ℝ≥0∞)} := by
    intro m t
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;>
      have hfin : T ω ≠ ∞ := (h2.trans_lt ENNReal.coe_lt_top).ne <;>
      simp only [sourcePoissonStoppedCount, hfin, ite_false, min_eq_left h2] at h1 ⊢ <;> exact h1
  refine ⟨hset, fun m t => ?_, fun t n => ⟨(poissonStoppingDyadic_isStoppingTime _ T hT n).min_const t,
    fun ω => min_le_right _ _, poissonStoppingDyadic_clipped_countable_range T n t⟩,
    fun t ω a b hab => min_le_min_right _ (poissonStoppingDyadic_antitone T ω hab),
    fun t ω => poissonStoppedCountApprox_tendsto E T t ω,
    sourcePoissonStoppedCount_stopping_measurable E hE T hT⟩
  have hloc := sourcePoissonStoppedCount_localized_measurable E hE T hT t
  have he : {ω | sourcePoissonStoppedCount E T ω ≤ m} ∩ {ω | T ω ≤ (t : ℝ≥0∞)} =
      (fun ω => if T ω ≤ (t : ℝ≥0∞) then sourcePoissonStoppedCount E T ω else 0) ⁻¹' Iic m ∩
        {ω | T ω ≤ (t : ℝ≥0∞)} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> simpa only [h2, ite_true] using h1
  rw [he]
  exact (hloc measurableSet_Iic).inter (hT t)


/-! ## The conditional Laplace transform -/

/-- Multi-time conditional Laplace transform (`t_1,…,t_n`, `θ ∈ ℝ_+^n`):
`E(e^{-∑θ_i N_{T+t_i}} 1_{T<∞} | F_T)
   = e^{-(∑θ_i) N_T} E(e^{-∑θ_i(N_{T+t_i}-N_T)} 1_{T<∞} | F_T) 1_{T<∞}
   = e^{-(∑θ_i) N_T} E(e^{-∑θ_i N_{t_i}}) 1_{T<∞} = φ(N_T) 1_{T<∞}`
with `φ(x) = E(e^{-∑θ_i(x+N_{t_i})})`. -/
theorem source_strong_markov_laplace (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    {n : ℕ} (t θ : Fin n → ℝ≥0) :
    let ind : Ω → ℝ := {ω | T ω < ∞}.indicator (fun _ => 1)
    let L : Ω → ℝ := fun ω =>
      Real.exp (-∑ i, (θ i : ℝ) * (sourcePoissonStoppedFuture E T ω (t i) : ℝ)) * ind ω
    let Z : Ω → ℝ := fun ω => Real.exp (-((∑ i, (θ i : ℝ)) * (sourcePoissonStoppedCount E T ω : ℝ)))
    let Y : Ω → ℝ := fun ω =>
      Real.exp (-∑ i, (θ i : ℝ) * (sourcePoissonStoppedShift E T ω (t i) : ℝ)) * ind ω
    let c : ℝ := ∫ ω, Real.exp (-∑ i, (θ i : ℝ) * (sourcePoissonIidPath E ω (t i) : ℝ)) ∂P
    let φ : ℕ → ℝ := fun x =>
      ∫ ω, Real.exp (-∑ i, (θ i : ℝ) * ((x : ℝ) + (sourcePoissonIidPath E ω (t i) : ℝ))) ∂P
    (P[L | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P] fun ω => Z ω * (P[Y | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT]) ω * ind ω) ∧
    (P[Y | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P] fun ω => c * ind ω) ∧
    (∀ x : ℕ, φ x = Real.exp (-((∑ i, (θ i : ℝ)) * x)) * c) ∧
    (P[L | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P] fun ω => φ (sourcePoissonStoppedCount E T ω) * ind ω) := by
  intro ind L Z Y c φ
  have hTm : Measurable T := hT.measurable'
  have hSm : MeasurableSet {ω | T ω < ∞} := measurableSet_lt hTm measurable_const
  have hFle : sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT ≤ mΩ := sourcePoissonStoppingSigma_le _ T hT
  have hSF : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] {ω | T ω < ∞} := by
    refine ⟨hSm, fun s => ?_⟩
    have he : {ω | T ω < ∞} ∩ {ω | T ω ≤ (s : ℝ≥0∞)} = {ω | T ω ≤ (s : ℝ≥0∞)} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun h => h.trans_lt ENNReal.coe_lt_top
    rw [he]; exact hT s
  have hsh : Measurable (sourcePoissonStoppedShift E T) :=
    measurable_sourcePoissonStoppedShift E hE T hTm
  have hfut : Measurable (sourcePoissonStoppedFuture E T) :=
    measurable_sourcePoissonStoppedFuture E hE T hTm
  have hcast : Measurable (fun k : ℕ => (k : ℝ)) := measurable_of_countable _
  have hind_m : Measurable ind := measurable_const.indicator hSm
  have hind_bd : ∀ ω, 0 ≤ ind ω ∧ ind ω ≤ 1 := by
    intro ω
    by_cases h : T ω < ∞ <;> simp [ind, h]
  have hexp_bd : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x)| ≤ 1 := by
    intro x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hsum_nonneg : ∀ (g : Fin n → ℕ), 0 ≤ ∑ i, (θ i : ℝ) * (g i : ℝ) :=
    fun g => Finset.sum_nonneg fun i _ => mul_nonneg (θ i).prop (Nat.cast_nonneg _)
  have hprod_bd : ∀ x : ℝ, 0 ≤ x → ∀ ω, |Real.exp (-x) * ind ω| ≤ 1 := by
    intro x hx ω
    rw [abs_mul, abs_of_nonneg (hind_bd ω).1]
    exact mul_le_one₀ (hexp_bd x hx) (hind_bd ω).1 (hind_bd ω).2
  have hYm : Measurable Y := by
    refine (Real.measurable_exp.comp (Measurable.neg ?_)).mul hind_m
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hcast.comp ((measurable_pi_apply (t i)).comp hsh))
  have hLm : Measurable L := by
    refine (Real.measurable_exp.comp (Measurable.neg ?_)).mul hind_m
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hcast.comp ((measurable_pi_apply (t i)).comp hfut))
  have hcountF : Measurable[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] (sourcePoissonStoppedCount E T) :=
    sourcePoissonStoppedCount_stopping_measurable E hE T hT
  have hZF : Measurable[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] Z :=
    (measurable_of_countable (fun k : ℕ => Real.exp (-((∑ i, (θ i : ℝ)) * (k : ℝ))))).comp hcountF
  have hZm : Measurable Z := hZF.mono hFle le_rfl
  have hYint : Integrable Y P :=
    Integrable.of_bound hYm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hprod_bd _ (hsum_nonneg _) ω)
  have hZbd : ∀ ω, |Z ω| ≤ 1 := fun ω =>
    hexp_bd _ (mul_nonneg (Finset.sum_nonneg fun i _ => (θ i).prop) (Nat.cast_nonneg _))
  have hZYint : Integrable (Z * Y) P :=
    Integrable.of_bound (hZm.mul hYm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_one₀ (hZbd ω) (abs_nonneg _) (hprod_bd _ (hsum_nonneg _) ω))
  -- decomposition `N_{T+t} = N_T + N*_t` on `{T<∞}`
  have hdec : L =ᵐ[P] Z * Y := by
    filter_upwards [sourcePoisson_stopped_future_reconstruction_ae P E rate hr hlaw hind T]
      with ω hω
    by_cases hfin : T ω < ∞
    · have hrec := congrFun (hω hfin)
      simp only [L, Z, Y, Pi.mul_apply, ind, indicator_of_mem (show ω ∈ {ω | T ω < ∞} from hfin),
        mul_one]
      rw [← Real.exp_add]
      congr 1
      simp only [hrec, sourcePoissonAddStart, Nat.cast_add, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      ring
    · simp only [L, Z, Y, Pi.mul_apply, ind,
        indicator_of_notMem (show ω ∉ {ω | T ω < ∞} from hfin), mul_zero]
  -- the conditional expectation of the increment factor
  have hY : P[Y | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P] fun ω => c * ind ω := by
    have hpath := sourcePoisson_iid_path_law P E hE rate hr hlaw hind
    have hg : Measurable (fun p : ℝ≥0 → ℕ => Real.exp (-∑ i, (θ i : ℝ) * (p (t i) : ℝ))) := by
      refine Real.measurable_exp.comp
        (Measurable.neg (f := fun p : ℝ≥0 → ℕ => ∑ i, (θ i : ℝ) * (p (t i) : ℝ)) ?_)
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (show Measurable fun p : ℝ≥0 → ℕ => ((p (t i) : ℕ) : ℝ) from
          hcast.comp (measurable_pi_apply (t i)))
    have hcl : ∫ p, Real.exp (-∑ i, (θ i : ℝ) * (p (t i) : ℝ)) ∂(sourcePoissonProcessLaw rate) = c := by
      rw [← hpath.map_eq, integral_map hpath.aemeasurable hg.aestronglyMeasurable]
    have hindic : ∀ (f : Ω → ℝ), (fun ω => f ω * ind ω) = {ω | T ω < ∞}.indicator f := by
      intro f; funext ω
      by_cases h : T ω < ∞
      · simp [ind, h]
      · simp [ind, h]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hFle hYint (fun s _ _ => ?_) (fun A hA _ => ?_)
      ?_).symm
    · exact (Integrable.of_bound (measurable_const.mul hind_m).aestronglyMeasurable |c|
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (by
            rw [abs_of_nonneg (hind_bd ω).1]; exact (hind_bd ω).2))).integrableOn
    · have hAm : MeasurableSet A := hA.1
      have h1 : ∫ ω in A, Y ω ∂P = (P (A ∩ {ω | T ω < ∞})).toReal * c := by
        change ∫ ω in A, (fun ω => Real.exp (-∑ i, (θ i : ℝ) *
          (sourcePoissonStoppedShift E T ω (t i) : ℝ)) * ind ω) ω ∂P = _
        rw [hindic, setIntegral_indicator hSm]
        rw [source_setIntegral_of_restricted_law P _ _ hsh _
          (sourcePoisson_stopped_shift_restricted_law P E hE rate hr hlaw hind T hT A hA) _ hg, hcl]
      have h2 : ∫ ω in A, c * ind ω ∂P = (P (A ∩ {ω | T ω < ∞})).toReal * c := by
        rw [integral_const_mul, show (fun ω => ind ω) = fun ω => (fun _ => (1:ℝ)) ω * ind ω by
          funext ω; ring, hindic, setIntegral_indicator hSm, setIntegral_const]
        simp [Measure.real, mul_comm]
      rw [h1, h2]
    · exact (measurable_const.mul (measurable_const.indicator hSF)).aestronglyMeasurable
  have hφ : ∀ x : ℕ, φ x = Real.exp (-((∑ i, (θ i : ℝ)) * x)) * c := by
    intro x
    simp only [φ, c]
    rw [← integral_const_mul]
    congr 1
    funext ω
    rw [← Real.exp_add]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  have hpull : P[L | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P] Z * P[Y | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] :=
    (condExp_congr_ae hdec).trans
      (condExp_mul_of_stronglyMeasurable_left hZF.stronglyMeasurable hZYint hYint)
  have hfinal : P[L | sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P] fun ω => φ (sourcePoissonStoppedCount E T ω) * ind ω := by
    filter_upwards [hpull, hY] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, hφ]
    simp only [Z]
    ring
  refine ⟨?_, hY, hφ, hfinal⟩
  filter_upwards [hpull, hY] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]
  have : ind ω * ind ω = ind ω := by
    by_cases h : T ω < ∞ <;> simp [ind, h]
  calc Z ω * (c * ind ω) = Z ω * c * (ind ω * ind ω) := by rw [this]; ring
    _ = Z ω * (c * ind ω) * ind ω := by ring

end Model

end ProSto.Poisson
