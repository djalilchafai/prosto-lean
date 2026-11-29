import ProSto.Poisson.NonExplosionFullSourceTheorem
import ProSto.Markov.SourceMarkovActualEdgeSupport
import ProSto.Markov.SourceDirectedTransitionGraph

/-! Source bindings for ch-poisson.tex lines 1469–1512: the actual
continuous-time chain `X_t = Z_{N_t}` built from the original Markov chain
`Z` and the original state/global-step exponential array `A`, its jump times
`T_n`, the conditional one-step laws at `T_n`, and the statement of the
non-explosion criterion `nonexpl` with its consequences (bounded rates,
initial law charging no transient state, poissonization, finite state space,
recurrent kernel, the Poisson shift example). Time `T_n` is the real partial
sum `sourcePoissonArrival` of the actual waits; `T_∞` is the extended sum
`nonExplosionTotalTime`; `X` is `sourceCtmcState`. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

section Deterministic

/-- Arrival sums of nonnegative waits are monotone. -/
theorem source_arrival_mono (w : ℕ → ℝ) (hp : ∀ i, 0 ≤ w i) {m n : ℕ} (h : m ≤ n) :
    sourcePoissonArrival w m ≤ sourcePoissonArrival w n := by
  unfold sourcePoissonArrival
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hp i)

theorem source_arrival_nonneg (w : ℕ → ℝ) (hp : ∀ i, 0 ≤ w i) (n : ℕ) :
    0 ≤ sourcePoissonArrival w n := by
  have := source_arrival_mono w hp (Nat.zero_le n)
  simpa [sourcePoissonArrival] using this

/-- The counting index is the bracket index, with no non-explosion hypothesis. -/
theorem source_count_eq_of_bracket (w : ℕ → ℝ) (hp : ∀ i, 0 < w i) (t : ℝ) (m : ℕ)
    (h1 : sourcePoissonArrival w m ≤ t) (h2 : t < sourcePoissonArrival w (m+1)) :
    sourcePoissonCount w t = m := by
  classical
  unfold sourcePoissonCount
  rw [Nat.find_eq_iff]
  refine ⟨Or.inl h2, ?_⟩
  intro n hn hc
  rcases hc with h | ⟨_, h⟩
  · have := source_arrival_mono w (fun i => (hp i).le) (show n+1 ≤ m from hn)
    linarith
  · exact h m h2

theorem source_partialTime_eq_ofReal_arrival {Ω S : Type*} (Z : ℕ → Ω → S)
    (A : S × ℕ → Ω → ℝ) (ω : Ω) (hp : ∀ k, 0 < sourceCtmcWait Z A k ω) (n : ℕ) :
    nonExplosionPartialTime (sourceCtmcHolding Z A) n ω =
      ENNReal.ofReal (sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) (n+1)) := by
  unfold nonExplosionPartialTime sourcePoissonArrival sourceCtmcHolding
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => (hp k).le)]

/-- Pathwise structure of the actual trajectory below `T_∞`. -/
theorem source_ctmc_path_structure_of_positive {Ω S : Type*} (Z : ℕ → Ω → S)
    (A : S × ℕ → Ω → ℝ) (ω : Ω) (hp : ∀ k, 0 < sourceCtmcWait Z A k ω) :
    let T : ℕ → ℝ := sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω)
    let Tinf := nonExplosionTotalTime (sourceCtmcHolding Z A) ω
    T 0 = 0 ∧ StrictMono T ∧ (∀ n, ENNReal.ofReal (T n) < Tinf) ∧
    (∀ n, sourceCtmcState Z A (T n).toNNReal ω = Z n ω) ∧
    sourceCtmcState Z A 0 ω = Z 0 ω ∧
    (∀ n (t : ℝ≥0), T n ≤ t → (t : ℝ) < T (n+1) → sourceCtmcState Z A t ω = Z n ω) ∧
    (∀ t : ℝ≥0, ENNReal.ofReal t < Tinf → ∃ n, T n ≤ t ∧ (t : ℝ) < T (n+1)) := by
  intro T Tinf
  have hw := hp
  have hT0 : T 0 = 0 := by simp [T, sourcePoissonArrival]
  have hstep (n : ℕ) : T n < T (n+1) := by
    simp only [T, sourcePoissonArrival, Finset.sum_range_succ]
    linarith [hw n]
  have hmono : StrictMono T := strictMono_nat_of_lt_succ hstep
  have hnn (n : ℕ) : 0 ≤ T n := hT0 ▸ hmono.monotone (Nat.zero_le n)
  have hcount (n : ℕ) (t : ℝ≥0) (h1 : T n ≤ t) (h2 : (t : ℝ) < T (n+1)) :
      sourceCtmcState Z A t ω = Z n ω := by
    unfold sourceCtmcState
    rw [source_count_eq_of_bracket _ hw t n h1 h2]
  have hle (n : ℕ) : ENNReal.ofReal (T (n+1)) ≤ Tinf := by
    rw [← source_partialTime_eq_ofReal_arrival Z A ω hp n]
    exact le_iSup (fun n => nonExplosionPartialTime (sourceCtmcHolding Z A) n ω) n
  refine ⟨hT0, hmono, ?_, ?_, ?_, hcount, ?_⟩
  · intro n
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hnn n) (hstep n))).2
      (hstep n)) (hle n)
  · intro n
    apply hcount n
    · rw [Real.coe_toNNReal _ (hnn n)]
    · rw [Real.coe_toNNReal _ (hnn n)]; exact hstep n
  · have := hcount 0 0 (by simp [hT0]) (by simpa [hT0] using hstep 0)
    simpa using this
  · intro t ht
    have hex : ∃ k, (t : ℝ) < T (k+1) := by
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp ht
      refine ⟨k, ?_⟩
      rw [source_partialTime_eq_ofReal_arrival Z A ω hp k] at hk
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hnn k) (hstep k))).1 hk
    classical
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, hT0]; exact t.prop
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hpos
      have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
      rw [hj]
      simpa using le_of_not_gt hmin

end Deterministic

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

/-- ch-poisson.tex 1469–1476. For the actual construction, almost surely:
`T_0=0`, `(T_n)` strictly increasing and below `T_∞`, `X_{T_n}=Z_n`, `X_0=Z_0`,
`X` constant equal to `Z_n` on `[T_n,T_{n+1})`, and every `t<T_∞` lies in such an
interval (so the trajectory on `[0,T_∞)` is piecewise constant with jump times
among the `T_n`, `n ≥ 1`). If `P` has zero diagonal, every `T_{n+1}` is a genuine
jump time: the state on `[T_n,T_{n+1})` differs from `X_{T_{n+1}}`. -/
theorem source_ctmc_trajectory_piecewise_constant (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure) :
    (∀ᵐ ω ∂C.measure,
      let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
      let T : ℕ → ℝ := sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω)
      let Tinf := nonExplosionTotalTime (sourceCtmcHolding Z A) ω
      T 0 = 0 ∧ StrictMono T ∧ (∀ n, ENNReal.ofReal (T n) < Tinf) ∧
      (∀ n, sourceCtmcState Z A (T n).toNNReal ω = Z n ω) ∧
      sourceCtmcState Z A 0 ω = Z 0 ω ∧
      (∀ n (t : ℝ≥0), T n ≤ t → (t : ℝ) < T (n+1) → sourceCtmcState Z A t ω = Z n ω) ∧
      (∀ t : ℝ≥0, ENNReal.ofReal t < Tinf → ∃ n, T n ≤ t ∧ (t : ℝ) < T (n+1))) ∧
    ((∀ z, C.transition z z = 0) →
      ∀ᵐ ω ∂C.measure,
        let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
        let T : ℕ → ℝ := sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω)
        ∀ n (t : ℝ≥0), T n ≤ t → (t : ℝ) < T (n+1) →
          sourceCtmcState Z A t ω ≠ sourceCtmcState Z A (T (n+1)).toNNReal ω) := by
  classical
  letI := C.probability
  have hpos := sourceCtmc_waits_positive_ae C.measure (fun k ω => C.trajectory ω k) A rate hr hlaw
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos] with ω hω
    exact source_ctmc_path_structure_of_positive _ A ω hω
  · intro hdiag
    filter_upwards [hpos, sourceMarkovProcess_estimP_positive_edges_ae C] with ω hω he
    intro Z T n t h1 h2
    have hs := source_ctmc_path_structure_of_positive Z A ω hω
    rw [hs.2.2.2.2.2.1 n t h1 h2, hs.2.2.2.1 (n+1)]
    intro heq
    have := he n
    change 0 < C.transition (Z n ω) (Z (n+1) ω) at this
    rw [← heq, hdiag] at this
    exact lt_irrefl _ this

/-- The event `{X_{T_n} = z}` coincides a.s. with `{Z_n = z}`. -/
theorem source_ctmc_state_at_jump_ae_eq (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure) (n : ℕ) (z : S) :
    {ω | sourceCtmcState (fun k ω => C.trajectory ω k) A
        (sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) n).toNNReal ω = z}
      =ᵐ[C.measure] {ω | C.trajectory ω n = z} := by
  filter_upwards [(source_ctmc_trajectory_piecewise_constant C A rate hr hlaw).1] with ω hω
  have h := hω.2.2.2.1 n
  change (sourceCtmcState _ A _ ω = z) = (C.trajectory ω n = z)
  rw [h]

/-- ch-poisson.tex 1477–1482. For every `z` with `ℙ(X_{T_n}=z)>0`, the
conditional law of `T_{n+1}-T_n` given `X_{T_n}=z` is `Exp(λ(z))`, and the
conditional law of `X_{T_{n+1}}` given `X_{T_n}=z` is `P(z,·)`. -/
theorem source_ctmc_jump_conditional_laws (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) (n : ℕ) (z : S) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    let T : ℕ → Ω → ℝ := fun m ω => sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) m
    let Ez : Set Ω := {ω | sourceCtmcState Z A (T n ω).toNNReal ω = z}
    C.measure Ez ≠ 0 →
      (C.measure[|Ez]).map (fun ω => T (n+1) ω - T n ω) = expMeasure (rate z) ∧
      ∀ y, C.measure[{ω | sourceCtmcState Z A (T (n+1) ω).toNNReal ω = y} | Ez] =
        C.transition z y := by
  intro Z T Ez hE
  classical
  letI := C.probability
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
  let Fz : Set Ω := {ω | C.trajectory ω n = z}
  have hFm : MeasurableSet Fz := (measurableSet_singleton z).preimage (hZ n)
  have hEF : Ez =ᵐ[C.measure] Fz := source_ctmc_state_at_jump_ae_eq C A rate hr hlaw n z
  have hcond : C.measure[|Ez] = C.measure[|Fz] := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hEF, Measure.restrict_congr_set hEF]
  have hFne : C.measure Fz ≠ 0 := by rwa [← measure_congr hEF]
  refine ⟨?_, ?_⟩
  · have hdiff : (fun ω => T (n+1) ω - T n ω) = sourceCtmcWait Z A n := by
      funext ω
      simp only [T, sourcePoissonArrival, Finset.sum_range_succ]
      ring
    have hm : Measurable (sourceCtmcWait Z A n) := sourceCtmcWait_measurable Z hZ A hA n
    have hind : IndepFun (Z n) (A (z, n)) C.measure :=
      hZA.comp (φ := fun w : ℕ → S => w n) (ψ := fun w : S × ℕ → ℝ => w (z, n))
        (by fun_prop) (by fun_prop)
    rw [hcond, hdiff]
    ext B hB
    rw [Measure.map_apply hm hB, ProbabilityTheory.cond_apply hFm]
    have hset : Fz ∩ sourceCtmcWait Z A n ⁻¹' B = Z n ⁻¹' {z} ∩ A (z, n) ⁻¹' B := by
      ext ω
      simp only [Fz, Z, sourceCtmcWait, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1]⟩
    rw [hset, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton z) hB]
    have hFz : C.measure (Z n ⁻¹' {z}) = C.measure Fz := rfl
    rw [hFz, ← mul_assoc, ENNReal.inv_mul_cancel hFne (measure_ne_top _ _), one_mul,
      ← Measure.map_apply (hA (z, n)) hB, (hlaw (z, n)).map_eq]
  · intro y
    rw [hcond]
    have hEy : {ω | sourceCtmcState Z A (T (n+1) ω).toNNReal ω = y}
        =ᵐ[C.measure] {ω | C.trajectory ω (n+1) = y} :=
      source_ctmc_state_at_jump_ae_eq C A rate hr hlaw (n+1) y
    unfold ProbabilityTheory.cond
    rw [Measure.smul_apply, Measure.restrict_apply' hFm, smul_eq_mul]
    have hI : {ω | sourceCtmcState Z A (T (n+1) ω).toNNReal ω = y} ∩ Fz
        =ᵐ[C.measure] {ω | C.trajectory ω n = z ∧ C.trajectory ω (n+1) = y} := by
      filter_upwards [hEy] with ω hω
      change (sourceCtmcState Z A (T (n+1) ω).toNNReal ω = y ∧ C.trajectory ω n = z) = _
      rw [hω]
      exact propext and_comm
    rw [measure_congr hI, sourceMarkovProcess_adjacent_joint, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel hFne (measure_ne_top _ _), mul_one]

/-- Bounded-rate hypothesis normalized with a positive bound. -/
theorem source_rate_bound_pos (rate : S → ℝ) (h : ∃ c : ℝ, ∀ s, rate s ≤ c) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, rate s ≤ c := by
  obtain ⟨c, hc⟩ := h
  exact ⟨max c 1, by positivity, fun s => (hc s).trans (le_max_left _ _)⟩

/-- Non-transient states are recurrent (source dichotomy). -/
theorem source_not_transient_recurrent (K : S → S → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (s : S)
    (h : ¬ sourceStateTransient K hK s) : sourceStateRecurrent K hK s := by
  classical
  by_contra h'
  exact h ((sourceStateTransient_iff_not_recurrent K hK s).2 h')

/-- ch-poisson.tex 1490–1503 (theorem `nonexpl`). For every `θ>0`,
`𝔼(e^{-θT_∞}) = 𝔼(∏_k (1+θ/λ(Z_k))^{-1})` (the infinite product being the
infimum of the finite products, so no junk value), `ℙ(T_∞=∞)=ℙ(∑_n 1/λ(Z_n)=∞)`,
and if `λ` is bounded or `Loi(Z_0)` charges no transient state of `P`, then
`T_∞=∞` a.s. and `X_t` is defined (unique bracket `T_n ≤ t < T_{n+1}`) for all
`t ≥ 0`. -/
theorem source_nonexpl_theorem (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    (∀ θ : ℝ, 0 < θ →
      (∀ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) =
        ⨅ n, ∏ k ∈ Finset.range (n+1), ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹)) ∧
      (∫⁻ ω, nonExplosionLaplaceWeight θ
        (nonExplosionTotalTime (sourceCtmcHolding Z A) ω) ∂C.measure) =
      ∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) ∂C.measure) ∧
    (C.measure {ω | nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞} =
      C.measure {ω | (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) = ∞}) ∧
    (((∃ c : ℝ, ∀ s, rate s ≤ c) ∨
      (∀ s, C.initialLaw s ≠ 0 → ¬ sourceStateTransient C.transition C.transition_row_sum s)) →
      ∀ᵐ ω ∂C.measure,
        nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞ ∧
        ∀ t : ℝ≥0, ∃! n : ℕ,
          sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) n ≤ t ∧
          (t : ℝ) < sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) (n+1)) := by
  intro Z
  have h := nonexpl_full_source_theorem C A hA rate hr hlaw hiA hZA
  refine ⟨fun θ hθ => ⟨fun ω => ?_, h.1 θ hθ⟩, h.2.1, fun hs => h.2.2 ?_⟩
  · exact (nonExplosion_prefixProduct_iInf_eq_rateLaplaceProduct θ hθ rate Z hr ω).symm
  · rcases hs with hb | ht
    · exact Or.inl (source_rate_bound_pos rate hb)
    · exact Or.inr fun s hs => source_not_transient_recurrent _ _ s (ht s hs)

/-- ch-poisson.tex 1483–1487 and 1511–1512. If `P` is recurrent (every state
recurrent), or `λ` is bounded, or `E` is finite, then `ℙ(T_∞=∞)=1` and the
trajectories are defined for every `t ∈ ℝ₊`. -/
theorem source_nonexplosion_recurrent_or_bounded_or_finite (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure)
    (hcase : (∀ s, sourceStateRecurrent C.transition C.transition_row_sum s) ∨
      (∃ c : ℝ, ∀ s, rate s ≤ c) ∨ Finite S) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    C.measure {ω | nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞} = 1 ∧
    ∀ᵐ ω ∂C.measure,
        nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞ ∧
        ∀ t : ℝ≥0, ∃! n : ℕ,
          sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) n ≤ t ∧
          (t : ℝ) < sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) (n+1) := by
  intro Z
  classical
  letI := C.probability
  have hb : ((∃ c : ℝ, ∀ s, rate s ≤ c) ∨
      (∀ s, C.initialLaw s ≠ 0 → ¬ sourceStateTransient C.transition C.transition_row_sum s)) := by
    rcases hcase with hrec | hbd | hfin
    · exact Or.inr fun s _ ht => (sourceStateTransient_iff_not_recurrent _ _ s).1 ht (hrec s)
    · exact Or.inl hbd
    · haveI := Fintype.ofFinite S
      exact Or.inl ⟨∑ s, rate s, fun s =>
        Finset.single_le_sum (fun i _ => (hr i).le) (Finset.mem_univ s)⟩
  have hae := (source_nonexpl_theorem C A hA rate hr hlaw hiA hZA).2.2 hb
  refine ⟨?_, hae⟩
  have h1 : ∀ᵐ ω ∂C.measure, nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞ :=
    hae.mono fun ω h => h.1
  have hc : C.measure {ω | nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞}ᶜ = 0 := by
    simpa only [ae_iff, Set.compl_ofPred] using h1
  have ht : Measurable (nonExplosionTotalTime (sourceCtmcHolding Z A)) := by
    have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
    unfold nonExplosionTotalTime nonExplosionPartialTime
    exact Measurable.iSup (fun n => Finset.measurable_sum _
      (fun k _ => sourceCtmcHolding_measurable Z hZ A hA k))
  exact (prob_compl_eq_zero_iff ((measurableSet_singleton ∞).preimage ht)).1 hc

/-- ch-poisson.tex 1506–1507. Poissonized chain: constant `λ ≡ c > 0` is
bounded, hence `ℙ(T_∞=∞)=1`, for an arbitrary kernel `P` (no recurrence
hypothesis at all). -/
theorem source_poissonized_nonexplosion (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (c : ℝ) (hc : 0 < c)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure c) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    C.measure {ω | nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞} = 1 :=
  (source_nonexplosion_recurrent_or_bounded_or_finite C A hA (fun _ => c) (fun _ => hc)
    hlaw hiA hZA (Or.inr (Or.inl ⟨c, fun _ => le_rfl⟩))).1

/-- The Poisson shift kernel `P(z,·)=δ_{z+1}` on `ℕ`. -/
def sourcePoissonShiftKernel (z y : ℕ) : ℝ≥0∞ := if y = z + 1 then 1 else 0

theorem sourcePoissonShiftKernel_row_sum (z : ℕ) : ∑' y, sourcePoissonShiftKernel z y = 1 := by
  unfold sourcePoissonShiftKernel
  rw [tsum_ite_eq]

/-- Every state of the shift kernel is transient (no recurrent state). -/
theorem source_poissonShift_no_recurrent_state (z : ℕ) :
    sourceStateTransient sourcePoissonShiftKernel sourcePoissonShiftKernel_row_sum z ∧
    ¬ sourceStateRecurrent sourcePoissonShiftKernel sourcePoissonShiftKernel_row_sum z := by
  have hpow (n : ℕ) : countableKernelPower sourcePoissonShiftKernel (n+1) z z = 0 := by
    by_contra hne
    obtain ⟨w, hw0, hwn, he⟩ := (kernelPower_pos_iff_transitionWalk sourcePoissonShiftKernel
      (n+1) z z).1 (pos_iff_ne_zero.2 hne)
    have hstep (i : ℕ) (hi : i < n+1) : w (i+1) = w i + 1 := by
      have := he i hi
      unfold sourcePoissonShiftKernel at this
      by_contra h
      simp [h] at this
    have hval (i : ℕ) (hi : i ≤ n+1) : w i = z + i := by
      induction i with
      | zero => simpa using hw0
      | succ i ih => rw [hstep i (by omega), ih (by omega)]; ring
    have := hval (n+1) le_rfl
    omega
  have hG : kernelGreenPotential sourcePoissonShiftKernel z z = 1 := by
    unfold kernelGreenPotential
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [hpow, tsum_zero, add_zero]
    simp [countableKernelPower]
  have ht : sourceStateTransient sourcePoissonShiftKernel sourcePoissonShiftKernel_row_sum z :=
    (sourceStateTransient_iff_green _ _ z).2 (by rw [hG]; exact ENNReal.one_lt_top)
  exact ⟨ht, (sourceStateTransient_iff_not_recurrent _ _ z).1 ht⟩

/-- ch-poisson.tex 1507–1509. Example: Poisson process, `E=ℕ`, `P(z,·)=δ_{z+1}`,
constant `λ`: no state is recurrent, yet `ℙ(T_∞=∞)=1`. -/
theorem source_poisson_shift_nonexplosion_without_recurrence (C : SourceMarkovProcess Ω ℕ)
    (hK : C.transition = sourcePoissonShiftKernel)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (c : ℝ) (hc : 0 < c)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure c) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    (∀ z, ¬ sourceStateRecurrent C.transition C.transition_row_sum z) ∧
    C.measure {ω | nonExplosionTotalTime
      (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞} = 1 := by
  refine ⟨fun z => ?_, source_poissonized_nonexplosion C A hA c hc hlaw hiA hZA⟩
  have h := (source_poissonShift_no_recurrent_state z).2
  have key : ∀ (K : ℕ → ℕ → ℝ≥0∞) (hK1 : ∀ z, ∑' y, K z y = 1), K = sourcePoissonShiftKernel →
      ¬ sourceStateRecurrent K hK1 z := by
    rintro K hK1 rfl
    exact h
  exact key _ _ hK

end ProSto.Poisson
