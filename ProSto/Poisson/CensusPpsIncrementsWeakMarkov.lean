import ProSto.Poisson.SourcePpsCharacterizationClauses

/-!
# Weak Markov property deduced from clause (ii) of `pps-carac`

Source: `ch-poisson.tex` (v2), lines 859–860: "La propriété de Markov faible du
théorème `pps-markov-faible` peut être déduite de (ii)", where `pps-markov-faible`
is stated at v2 lines 530–539 and `pps-carac` (setting and clause (ii)) at
v2 lines 827–843.

We take a process `N : Ω → ℝ → ℕ` satisfying exactly the setting of `pps-carac`
(measurable coordinates at times `t ≥ 0`, `N_0 = 0` a.s., a.s. nondecreasing and
right-continuous paths on `ℝ_+`) and clause (ii) (`PpsSourcePoissonIncrements`), with
`λ > 0`, and prove, *for this very `N`*, every conclusion of `pps-markov-faible`:

* the shifted process `t ↦ N_{s+t} - N_s` (real time) again satisfies the setting
  and clause (ii) — directly from (ii) applied to the shifted grid — hence also
  clause (i) (it is the counting process of iid `Exp(λ)` tops);
* the shifted path `(N_{s+t} - N_s)_{t ≥ 0}` has the law `sourcePoissonProcessLaw λ`
  of a `PPS(0,λ)`, which is also the law of `(N_t)_{t ≥ 0}` itself;
* it is independent of `F_s = σ(N_u, u ∈ [0,s])`, in particular of `N_s`;
* for every `m`, on `{N_s = m}`: unnormalized form for all `m` (null events
  included) and, when `P(N_s = m) ≠ 0`, under `P(· | N_s = m)` the future path
  `(N_{s+t})_{t ≥ 0}` has law `PPS(m,λ)` (`sourcePoissonStartedLaw λ m`) and is
  independent of `F_s`.

The independence/conditional statements are obtained by composing
`source_pps_carac` ((ii) ⇒ (i), which gives iid `Exp(λ)` waits `E` with `N` equal
a.s., simultaneously for all `t ≥ 0`, to the counting process of `E`) with the
accepted weak-Markov endpoint `pps_markov_faible_full_source`, and transporting
along this almost-sure path identity.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- `F_s = σ(N_u, u ∈ [0,s])` for a real-time process `N`. -/
@[instance_reducible]
def censusPpsPastSigma {Ω : Type*} (N : Ω → ℝ → ℕ) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ u : {u : ℝ≥0 // u ≤ s}, MeasurableSpace.comap (fun ω => N ω (u.val : ℝ)) inferInstance

/-- The past path `(N_u)_{u ∈ [0,s]}`. -/
def censusPpsPast {Ω : Type*} (N : Ω → ℝ → ℕ) (s : ℝ≥0) (ω : Ω) :
    {u : ℝ≥0 // u ≤ s} → ℕ := fun u => N ω (u.val : ℝ)

/-- The shifted path `(N_{s+t} - N_s)_{t ≥ 0}`. -/
def censusPpsShift {Ω : Type*} (N : Ω → ℝ → ℕ) (s : ℝ≥0) (ω : Ω) : ℝ≥0 → ℕ :=
  fun t => N ω ((s + t : ℝ≥0) : ℝ) - N ω (s : ℝ)

/-- The future path `(N_{s+t})_{t ≥ 0}`. -/
def censusPpsFuture {Ω : Type*} (N : Ω → ℝ → ℕ) (s : ℝ≥0) (ω : Ω) : ℝ≥0 → ℕ :=
  fun t => N ω ((s + t : ℝ≥0) : ℝ)

theorem censusPpsPastSigma_eq {Ω : Type*} (N : Ω → ℝ → ℕ) (s : ℝ≥0) :
    censusPpsPastSigma N s = MeasurableSpace.comap (censusPpsPast N s) inferInstance := by
  symm
  exact MeasurableSpace.comap_process_pi (fun u : {u : ℝ≥0 // u ≤ s} =>
    fun ω => N ω (u.val : ℝ))

/-- Direct deduction from (ii): the real-time shifted process `t ↦ N_{s+t} - N_s`
satisfies the setting of `pps-carac` and clause (ii) (hence also clause (i)). -/
theorem census_pps_shift_poisson_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    (rate : ℝ) (hr : 0 < rate) (hII : PpsSourcePoissonIncrements P N rate)
    (s : ℝ) (hs : 0 ≤ s) :
    let S : Ω → ℝ → ℕ := fun ω t => N ω (s + t) - N ω s
    (∀ t : ℝ, 0 ≤ t → Measurable (fun ω => S ω t)) ∧
    (∀ ω, S ω 0 = 0) ∧
    (∀ᵐ ω ∂P, ∀ u t : ℝ, 0 ≤ u → u ≤ t → S ω u ≤ S ω t) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (S ω) (Ici t) t) ∧
    PpsSourcePoissonIncrements P S rate ∧
    PpsSourceCounting P S rate := by
  intro S
  have hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => S ω t) := fun t ht =>
    (hN _ (add_nonneg hs ht)).sub (hN _ hs)
  have hzero : ∀ ω, S ω 0 = 0 := fun ω => by simp [S]
  have hmonoS : ∀ᵐ ω ∂P, ∀ u t : ℝ, 0 ≤ u → u ≤ t → S ω u ≤ S ω t := by
    filter_upwards [hmono] with ω hω u t hu hut
    exact Nat.sub_le_sub_right (hω _ _ (add_nonneg hs hu) (by linarith)) _
  have hcontS : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (S ω) (Ici t) t := by
    filter_upwards [hcont] with ω hω t ht
    have h1 : ContinuousWithinAt (fun u => N ω (s + u)) (Ici t) t := by
      refine (hω (s + t) (add_nonneg hs ht)).comp (continuous_const.add continuous_id).continuousWithinAt ?_
      intro u hu
      simp only [mem_Ici] at hu ⊢
      linarith
    exact ((continuous_of_discreteTopology (f := fun k : ℕ => k - N ω s)).continuousAt).comp_continuousWithinAt h1
  -- increments of `S` coincide a.s. with increments of `N` over the shifted grid
  have hinc : ∀ u t : ℝ, 0 ≤ u →
      (fun ω => S ω t - S ω u) =ᵐ[P] fun ω => N ω (s + t) - N ω (s + u) := by
    intro u t hu
    filter_upwards [hmono] with ω hω
    exact Nat.sub_sub_sub_cancel_right (hω s (s + u) hs (by linarith))
  have hIIS : PpsSourcePoissonIncrements P S rate := by
    refine ⟨?_, ?_⟩
    · intro n time h0 hgrid
      have h := hII.1 n (fun i => s + time i) (fun i => add_nonneg hs (h0 i))
        (fun i => by simpa using hgrid i)
      exact h.congr fun i => (hinc _ _ (h0 i.castSucc)).symm
    · intro u t hu hut
      have h := hII.2 (s + u) (s + t) (add_nonneg hs hu) (by linarith)
      rw [show s + t - (s + u) = t - u by ring] at h
      exact h.congr (hinc u t hu)
  have hI : PpsSourceCounting P S rate :=
    ((source_pps_carac P S hmeas (Eventually.of_forall hzero) hmonoS hcontS rate hr).out 2 1).mp
      hIIS
  exact ⟨hmeas, hzero, hmonoS, hcontS, hIIS, hI⟩

/-- `ch-poisson.tex` v2 l.859–860 (with `pps-markov-faible`, v2 l.530–539, and
`pps-carac`, v2 l.827–843): for `N` satisfying the setting of `pps-carac` and
clause (ii), with `λ > 0`, all conclusions of the weak Markov property hold for
`N` itself. -/
theorem census_pps_markov_faible_of_poisson_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    (rate : ℝ) (hr : 0 < rate) (hII : PpsSourcePoissonIncrements P N rate) :
    HasLaw (fun ω (t : ℝ≥0) => N ω (t : ℝ)) (sourcePoissonProcessLaw rate) P ∧
    (∀ s : ℝ≥0,
      PpsSourcePoissonIncrements P (fun ω t => N ω ((s : ℝ) + t) - N ω (s : ℝ)) rate ∧
      HasLaw (censusPpsShift N s) (sourcePoissonProcessLaw rate) P ∧
      Indep (MeasurableSpace.comap (censusPpsShift N s) inferInstance)
        (censusPpsPastSigma N s) P ∧
      IndepFun (censusPpsShift N s) (fun ω => N ω (s : ℝ)) P) ∧
    (∀ (s : ℝ≥0) (m : ℕ) (B : Set ({u : ℝ≥0 // u ≤ s} → ℕ)), MeasurableSet B →
      (P.restrict {ω | N ω (s : ℝ) = m ∧ censusPpsPast N s ω ∈ B}).map
          (censusPpsFuture N s) =
        P {ω | N ω (s : ℝ) = m ∧ censusPpsPast N s ω ∈ B} •
          sourcePoissonStartedLaw rate m) ∧
    (∀ (s : ℝ≥0) (m : ℕ), P {ω | N ω (s : ℝ) = m} ≠ 0 →
      HasLaw (censusPpsFuture N s) (sourcePoissonStartedLaw rate m)
        (cond P {ω | N ω (s : ℝ) = m}) ∧
      Indep (MeasurableSpace.comap (censusPpsFuture N s) inferInstance)
        (censusPpsPastSigma N s) (cond P {ω | N ω (s : ℝ) = m})) := by
  obtain ⟨E, hE, hlaw, hind, hrep⟩ :=
    ((source_pps_carac P N hN hzero hmono hcont rate hr).out 2 1).mp hII
  have hM := pps_markov_faible_full_source P E hE rate hr hlaw hind
  -- the almost-sure path identity, for all nonnegative times simultaneously
  have hpt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N ω (t : ℝ) = sourcePoissonIidPath E ω t := by
    filter_upwards [hrep] with ω hω t
    exact hω t t.2
  have hpath : (fun ω (t : ℝ≥0) => N ω (t : ℝ)) =ᵐ[P] sourcePoissonIidPath E := by
    filter_upwards [hpt] with ω hω
    funext t; exact hω t
  have hshift : ∀ s, censusPpsShift N s =ᵐ[P] sourcePoissonIidShift E s := by
    intro s
    filter_upwards [hpt] with ω hω
    funext t
    simp only [censusPpsShift, sourcePoissonIidShift, sourcePoissonShiftedPath]
    rw [hω (s + t), hω s]; rfl
  have hfut : ∀ s, censusPpsFuture N s =ᵐ[P] sourcePoissonIidFuture E s := by
    intro s
    filter_upwards [hpt] with ω hω
    funext t
    simp only [censusPpsFuture, sourcePoissonIidFuture]
    exact hω (s + t)
  have hpast : ∀ s, censusPpsPast N s =ᵐ[P] sourcePoissonIidPast E s := by
    intro s
    filter_upwards [hpt] with ω hω
    funext u
    simp only [censusPpsPast]
    rw [hω u.val]; rfl
  have hNs : ∀ s : ℝ≥0, (fun ω => N ω (s : ℝ)) =ᵐ[P] fun ω => sourcePoissonIidPath E ω s := by
    intro s
    filter_upwards [hpt] with ω hω
    exact hω s
  have hset : ∀ (s : ℝ≥0) (m : ℕ),
      ({ω | N ω (s : ℝ) = m} : Set Ω) =ᵐ[P] {ω | sourcePoissonIidPath E ω s = m} := by
    intro s m
    filter_upwards [hNs s] with ω hω
    rw [hω]
  have hcond : ∀ (s : ℝ≥0) (m : ℕ),
      cond P {ω | N ω (s : ℝ) = m} = cond P {ω | sourcePoissonIidPath E ω s = m} := by
    intro s m
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_congr_set (hset s m), measure_congr (hset s m)]
  refine ⟨hM.1.congr hpath, fun s => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (census_pps_shift_poisson_increments P N hN hmono hcont rate hr hII s s.2).2.2.2.2.1
  · exact (hM.2.2.1 s).1.congr (hshift s)
  · have h := (hM.2.2.1 s).2.1
    rw [sourcePoissonIidPastSigma_eq, ← IndepFun_iff_Indep] at h
    rw [censusPpsPastSigma_eq, ← IndepFun_iff_Indep]
    exact h.congr (hshift s).symm (hpast s).symm
  · exact (hM.2.2.1 s).2.2.1.congr (hshift s).symm (hNs s).symm
  · intro s m B hB
    have hAB : ({ω | N ω (s : ℝ) = m ∧ censusPpsPast N s ω ∈ B} : Set Ω) =ᵐ[P]
        {ω | sourcePoissonIidPath E ω s = m ∧ sourcePoissonIidPast E s ω ∈ B} := by
      filter_upwards [hNs s, hpast s] with ω h1 h2
      rw [h1, h2]
    rw [Measure.restrict_congr_set hAB, measure_congr hAB,
      Measure.map_congr (ae_restrict_of_ae (hfut s))]
    exact hM.2.2.2.1 s m B hB
  · intro s m hm
    rw [measure_congr (hset s m)] at hm
    have h := hM.2.2.2.2 s m hm
    have hac := (cond_absolutelyContinuous (μ := P) (s := {ω | sourcePoissonIidPath E ω s = m}))
    rw [hcond s m]
    refine ⟨h.1.congr (hac.ae_le (hfut s)), ?_⟩
    have h2 := h.2
    rw [sourcePoissonIidPastSigma_eq, ← IndepFun_iff_Indep] at h2
    rw [censusPpsPastSigma_eq, ← IndepFun_iff_Indep]
    exact h2.congr (EventuallyEq.symm (hac.ae_le (hfut s))) (EventuallyEq.symm (hac.ae_le (hpast s)))

end ProSto.Poisson
