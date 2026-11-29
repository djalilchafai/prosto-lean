import ProSto.Poisson.PpsStrongMarkovFullSourceTheorem
import ProSto.Poisson.SourcePoissonCountGlobalRightContinuity
import ProSto.Poisson.SourcePoissonCountAtDiscreteStopping

/-!
# Strong Markov property of the PPS: statement, stopping times and examples

Source: `ch-poisson.tex`, theorem `strong:markov:pp` (lines 599–615) and the
paragraph on stopping times (lines 619–628).

* The statement is bound to the accepted `pps_strong_markov_full_source`.
* Stopping times are Mathlib's `IsStoppingTime` for `[0,∞]`-valued maps.
* Hitting times `inf{t ≥ 0 : …}` (with `inf ∅ = ∞`) of the raw natural
  filtration are proved to be stopping times for every process whose paths
  are right-locally constant at every time (which holds for every outcome of
  the actual count path, exceptional waits included): first entrance into a
  right-open set, `inf{t≥0 : N_t ≥ at+b}` and `inf{t>0 : N_t/t ∉ [a,b]}`
  for arbitrary real `a,b`.
* `S 1_A + T 1_{A^c}` is a stopping time for `A ∈ F_S ∩ F_T`.
* The printed claim `{T_n ≤ t} = {N_t ≥ n} ∈ F_t`, so that the arrival time
  `T_n = E_1+⋯+E_n` is a stopping time, is false literally for the raw natural
  filtration on the canonical clock space, because of a null exceptional
  outcome; a labelled counterexample and corrected statements are given.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- Theorem `strong:markov:pp`, all clauses, for the original process and an
arbitrary (possibly infinite) stopping time of its natural filtration. -/
theorem source_strong_markov_theorem
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) :
    (∀ t : ℝ≥0, sourcePoissonNaturalFiltration E hE t =
      ⨆ u : {u : ℝ≥0 // u ≤ t},
        MeasurableSpace.comap (fun ω => sourcePoissonIidPath E ω u.val) inferInstance) ∧
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A ↔
      (MeasurableSet A ∧ ∀ t : ℝ≥0,
        MeasurableSet[sourcePoissonNaturalFiltration E hE t] (A ∩ {ω | T ω ≤ (t : ℝ≥0∞)}))) ∧
    Measurable[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT]
      (sourcePoissonStoppedCount E T) ∧
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      (P.restrict (A ∩ {ω | T ω < ∞})).map (sourcePoissonStoppedShift E T) =
        P (A ∩ {ω | T ω < ∞}) • sourcePoissonProcessLaw rate) ∧
    (P {ω | T ω < ∞} ≠ 0 →
      HasLaw (sourcePoissonStoppedShift E T) (sourcePoissonProcessLaw rate)
        (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
      Indep (MeasurableSpace.comap (sourcePoissonStoppedShift E T) inferInstance)
        (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)
        (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
      IndepFun (sourcePoissonStoppedShift E T) (sourcePoissonStoppedCount E T)
        (ProbabilityTheory.cond P {ω | T ω < ∞})) ∧
    (∀ (m : ℕ) (A : Set Ω),
      MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      (P.restrict (A ∩ {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m})).map
        (sourcePoissonStoppedFuture E T) =
          P (A ∩ {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}) •
            sourcePoissonStartedLaw rate m) ∧
    (∀ m : ℕ, P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m} ≠ 0 →
      HasLaw (sourcePoissonStoppedFuture E T) (sourcePoissonStartedLaw rate m)
        (ProbabilityTheory.cond P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}) ∧
      Indep (MeasurableSpace.comap (sourcePoissonStoppedFuture E T) inferInstance)
        (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)
        (ProbabilityTheory.cond P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m})) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ :=
    pps_strong_markov_full_source P E hE rate hr hlaw hind T hT
  exact ⟨fun t => rfl, fun A => Iff.rfl, h1, h2, h3, h4, h5⟩

/-- Definition of a stopping time: `T : Ω → [0,∞]` with `{T ≤ t} ∈ F_t`. -/
theorem source_stopping_time_def {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 m) (T : Ω → ℝ≥0∞) :
    IsStoppingTime ℱ T ↔ ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | T ω ≤ (t : ℝ≥0∞)} :=
  Iff.rfl

/-! ## Hitting times of right-locally-constant processes -/

/-- Every path value persists on a right neighbourhood of every time. -/
def SourceRightLocConst (f : ℝ≥0 → ℕ) : Prop := ∀ t, ∀ᶠ u in 𝓝[≥] t, f u = f t

/-- `inf C` in `[0,∞]`, with `inf ∅ = ∞`. -/
def sourceHit (C : Set ℝ≥0) : ℝ≥0∞ := ⨅ s ∈ C, (s : ℝ≥0∞)

theorem sourceIidPath_rightLocConst {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω) :
    SourceRightLocConst (sourcePoissonIidPath E ω) := by
  intro t
  obtain ⟨b, hb, hconst⟩ := sourcePoissonCount_rightLocallyConstant (fun i => E i ω) t
  have hU : ∀ᶠ u : ℝ≥0 in 𝓝 t, (u : ℝ) < b :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Iio_mem_nhds hb)
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with u hu htu
  exact hconst u (by exact_mod_cast htu) hu

theorem sourceRightLocConst_Ico {f : ℝ≥0 → ℕ} (hf : SourceRightLocConst f) (t : ℝ≥0) :
    ∃ b, t < b ∧ ∀ u, t ≤ u → u < b → f u = f t := by
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp (hf t)
  exact ⟨b, hb, fun u h1 h2 => hsub ⟨h1, h2⟩⟩

/-- `inf{s : Q(s,f_s)} ≤ t` iff some `s<t` qualifies, or the value `f_t`
qualifies at times arbitrarily close to `t` from the right. -/
theorem sourceHit_le_iff {f : ℝ≥0 → ℕ} (hf : SourceRightLocConst f)
    (Q : ℝ≥0 → ℕ → Prop) (t : ℝ≥0) :
    sourceHit {s | Q s (f s)} ≤ t ↔ (∃ s, Q s (f s) ∧ s < t) ∨
      (∀ ε : ℝ≥0, 0 < ε → ∃ s, t ≤ s ∧ s < t + ε ∧ Q s (f t)) := by
  obtain ⟨b, hb, hc⟩ := sourceRightLocConst_Ico hf t
  constructor
  · intro h
    by_cases h1 : ∃ s, Q s (f s) ∧ s < t
    · exact Or.inl h1
    · right
      intro ε hε
      have hlt : (t : ℝ≥0∞) < ((min b (t + ε) : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast lt_min hb (lt_add_of_pos_right t hε)
      obtain ⟨s, hs, hslt⟩ : ∃ s ∈ {s | Q s (f s)}, (s : ℝ≥0∞) < ((min b (t + ε) : ℝ≥0) : ℝ≥0∞) := by
        have := h.trans_lt hlt
        simp only [sourceHit, iInf_lt_iff] at this
        obtain ⟨s, hs, h⟩ := this
        exact ⟨s, hs, h⟩
      have hslt' : s < min b (t + ε) := by exact_mod_cast hslt
      have hts : t ≤ s := by
        by_contra hst
        exact h1 ⟨s, hs, lt_of_not_ge hst⟩
      refine ⟨s, hts, hslt'.trans_le (min_le_right _ _), ?_⟩
      have := hc s hts (hslt'.trans_le (min_le_left _ _))
      rw [← this]
      exact hs
  · rintro (⟨s, hs, hst⟩ | h)
    · exact (biInf_le (fun s : ℝ≥0 => (s : ℝ≥0∞)) hs).trans (by exact_mod_cast hst.le)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hpos : 0 < min b (t + ε) - t := tsub_pos_of_lt (lt_min hb (lt_add_of_pos_right t hε))
      obtain ⟨s, hts, hst, hq⟩ := h _ hpos
      rw [add_tsub_cancel_of_le (le_min hb.le (le_self_add))] at hst
      have hfs := hc s hts (hst.trans_le (min_le_left _ _))
      have hmem : s ∈ {s | Q s (f s)} := by
        show Q s (f s)
        rw [hfs]; exact hq
      calc sourceHit {s | Q s (f s)} ≤ (s : ℝ≥0∞) := biInf_le (fun s : ℝ≥0 => (s : ℝ≥0∞)) hmem
        _ ≤ ((t + ε : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast (hst.trans_le (min_le_right _ _)).le
        _ = (t : ℝ≥0∞) + ε := by push_cast; rfl

/-- In a right-open set, existence before `t` is decided on a dense set. -/
theorem source_exists_lt_of_rightOpen {C D : Set ℝ≥0} (hD : Dense D)
    (hC : ∀ s ∈ C, ∀ᶠ u in 𝓝[≥] s, u ∈ C) (t : ℝ≥0) :
    (∃ s ∈ C, s < t) ↔ ∃ d ∈ D, d ∈ C ∧ d < t := by
  constructor
  · rintro ⟨s, hs, hst⟩
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp (hC s hs)
    obtain ⟨d, hdD, hd⟩ := hD.exists_between (lt_min hb hst)
    exact ⟨d, hdD, hsub ⟨hd.1.le, hd.2.trans_le (min_le_left _ _)⟩,
      hd.2.trans_le (min_le_right _ _)⟩
  · rintro ⟨d, -, hd, hdt⟩
    exact ⟨d, hd, hdt⟩

/-- In an order-connected set, a value of a right-locally-constant path is
attained at a point of a dense set or at the greatest element. -/
theorem source_exists_mem_ordConnected {f : ℝ≥0 → ℕ} (hf : SourceRightLocConst f)
    {A D : Set ℝ≥0} (hD : Dense D) (hA : A.OrdConnected) (k : ℕ) :
    (∃ s ∈ A, f s = k) ↔ ∃ s ∈ A ∩ (D ∪ upperBounds A), f s = k := by
  constructor
  · rintro ⟨s, hs, hfs⟩
    by_cases hu : s ∈ upperBounds A
    · exact ⟨s, ⟨hs, Or.inr hu⟩, hfs⟩
    · obtain ⟨a, ha, hsa⟩ : ∃ a ∈ A, s < a := by
        simp only [mem_upperBounds, not_forall, not_le] at hu
        obtain ⟨a, ha, h⟩ := hu
        exact ⟨a, ha, h⟩
      obtain ⟨b, hb, hc⟩ := sourceRightLocConst_Ico hf s
      obtain ⟨d, hdD, hd⟩ := hD.exists_between (lt_min hsa hb)
      refine ⟨d, ⟨hA.out hs ha ⟨hd.1.le, (hd.2.trans_le (min_le_left _ _)).le⟩, Or.inl hdD⟩, ?_⟩
      rw [hc d hd.1.le (hd.2.trans_le (min_le_right _ _)), hfs]
  · rintro ⟨s, ⟨hs, -⟩, hfs⟩
    exact ⟨s, hs, hfs⟩

theorem source_ordConnected_inter_upperBounds_countable (A D : Set ℝ≥0) (hD : D.Countable) :
    (A ∩ (D ∪ upperBounds A)).Countable := by
  have h2 : (A ∩ upperBounds A).Subsingleton := by
    intro x hx y hy
    exact le_antisymm (hy.2 hx.1) (hx.2 hy.1)
  refine (hD.union h2.countable).mono ?_
  rintro x ⟨hxA, hx | hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨hxA, hx⟩

section Hitting

variable {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 m) (X : Ω → ℝ≥0 → ℕ)

/-- The disjunct depending only on the present value is `F_t`-measurable. -/
theorem source_present_value_measurable
    (hX : ∀ s t : ℝ≥0, s ≤ t → Measurable[ℱ t] (fun ω => X ω s)) (t : ℝ≥0) (R : ℕ → Prop) :
    MeasurableSet[ℱ t] {ω | R (X ω t)} :=
  (hX t t le_rfl) (MeasurableSet.of_discrete (s := {k | R k}))

/-- First entrance into a right-open set is a stopping time of any filtration
to which the process is adapted. -/
theorem source_hit_rightOpen_isStoppingTime
    (hX : ∀ s t : ℝ≥0, s ≤ t → Measurable[ℱ t] (fun ω => X ω s))
    (hrlc : ∀ ω, SourceRightLocConst (X ω)) (Q : ℝ≥0 → ℕ → Prop)
    (hQ : ∀ ω, ∀ s, Q s (X ω s) → ∀ᶠ u in 𝓝[≥] s, Q u (X ω u)) :
    IsStoppingTime ℱ (fun ω => sourceHit {s | Q s (X ω s)}) := by
  intro t
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let R : ℕ → Prop := fun k => ∀ ε : ℝ≥0, 0 < ε → ∃ s, t ≤ s ∧ s < t + ε ∧ Q s k
  have he : {ω | sourceHit {s | Q s (X ω s)} ≤ (t : ℝ≥0∞)} =
      (⋃ d ∈ D ∩ Iio t, {ω | Q d (X ω d)}) ∪ {ω | R (X ω t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_Iio, exists_prop]
    rw [sourceHit_le_iff (hrlc ω) Q t]
    have h := source_exists_lt_of_rightOpen (C := {s | Q s (X ω s)}) hD (hQ ω) t
    simp only [mem_ofPred_eq] at h
    constructor
    · rintro (⟨s, hs, hst⟩ | h2)
      · obtain ⟨d, hdD, hd, hdt⟩ := h.mp ⟨s, hs, hst⟩
        exact Or.inl ⟨d, ⟨hdD, hdt⟩, hd⟩
      · exact Or.inr h2
    · rintro (⟨d, ⟨hdD, hdt⟩, hd⟩ | h2)
      · exact Or.inl ⟨d, hd, hdt⟩
      · exact Or.inr h2
  change MeasurableSet[ℱ t] {ω | sourceHit {s | Q s (X ω s)} ≤ (t : ℝ≥0∞)}
  rw [he]
  refine MeasurableSet.union ?_ (source_present_value_measurable ℱ X hX t R)
  refine MeasurableSet.biUnion (hDc.mono inter_subset_left) fun d hd => ?_
  exact ℱ.mono hd.2.le _ (source_present_value_measurable ℱ X hX d (Q d))

/-- Hitting time of a value: `inf{t ≥ 0 : X_t = n}` is a stopping time. -/
theorem source_hit_value_isStoppingTime
    (hX : ∀ s t : ℝ≥0, s ≤ t → Measurable[ℱ t] (fun ω => X ω s))
    (hrlc : ∀ ω, SourceRightLocConst (X ω)) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => sourceHit {s | X ω s = n}) := by
  refine source_hit_rightOpen_isStoppingTime ℱ X hX hrlc (fun _ k => k = n) ?_
  intro ω s hs
  filter_upwards [hrlc ω s] with u hu
  exact hu.trans hs

/-- `inf{t ≥ 0 : X_t ≥ a t + b}` is a stopping time, for arbitrary real `a,b`. -/
theorem source_hit_moving_boundary_isStoppingTime
    (hX : ∀ s t : ℝ≥0, s ≤ t → Measurable[ℱ t] (fun ω => X ω s))
    (hrlc : ∀ ω, SourceRightLocConst (X ω)) (a b : ℝ) :
    IsStoppingTime ℱ (fun ω => sourceHit {s | (X ω s : ℝ) ≥ a * s + b}) := by
  intro t
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let A : ℕ → Set ℝ≥0 := fun k => {s | s < t ∧ (k : ℝ) ≥ a * s + b}
  have hA : ∀ k, (A k).OrdConnected := by
    intro k
    refine ⟨fun x hx y hy z hz => ⟨lt_of_le_of_lt hz.2 hy.1, ?_⟩⟩
    have hx2 := hx.2
    have hy2 := hy.2
    have hxz : (x : ℝ) ≤ z := by exact_mod_cast hz.1
    have hzy : (z : ℝ) ≤ y := by exact_mod_cast hz.2
    rcases le_total 0 a with ha | ha
    · nlinarith
    · nlinarith
  let G : ℕ → Set ℝ≥0 := fun k => A k ∩ (D ∪ upperBounds (A k))
  let R : ℕ → Prop := fun k => ∀ ε : ℝ≥0, 0 < ε → ∃ s, t ≤ s ∧ s < t + ε ∧
          (k : ℝ) ≥ a * s + b
  have he : {ω | sourceHit {s | (X ω s : ℝ) ≥ a * s + b} ≤ (t : ℝ≥0∞)} =
      (⋃ k : ℕ, ⋃ s ∈ G k, {ω | X ω s = k}) ∪ {ω | R (X ω t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
    change sourceHit {s | (fun s k => (k : ℝ) ≥ a * s + b) s (X ω s)} ≤ (t : ℝ≥0∞) ↔ _
    rw [sourceHit_le_iff (hrlc ω) (fun s k => (k : ℝ) ≥ a * s + b) t]
    have hiff : (∃ s, (X ω s : ℝ) ≥ a * s + b ∧ s < t) ↔
        ∃ k : ℕ, ∃ s ∈ G k, X ω s = k := by
      constructor
      · rintro ⟨s, hs, hst⟩
        refine ⟨X ω s, ?_⟩
        exact (source_exists_mem_ordConnected (hrlc ω) hD (hA (X ω s)) (X ω s)).mp
          ⟨s, ⟨hst, hs⟩, rfl⟩
      · rintro ⟨k, s, hsG, hsk⟩
        refine ⟨s, ?_, hsG.1.1⟩
        rw [hsk]; exact hsG.1.2
    constructor
    · rintro (h | h)
      · exact Or.inl (hiff.mp h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (hiff.mpr h)
      · exact Or.inr h
  change MeasurableSet[ℱ t] {ω | sourceHit {s | (X ω s : ℝ) ≥ a * s + b} ≤ (t : ℝ≥0∞)}
  rw [he]
  refine MeasurableSet.union ?_ (source_present_value_measurable ℱ X hX t R)
  refine MeasurableSet.iUnion fun k => ?_
  refine MeasurableSet.biUnion (source_ordConnected_inter_upperBounds_countable _ D hDc)
    fun s hs => ?_
  exact ℱ.mono hs.1.1.le _ (source_present_value_measurable ℱ X hX s (fun j => j = k))

/-- `inf{t > 0 : X_t / t ∉ [a,b]}` is a stopping time, for arbitrary real `a,b`. -/
theorem source_hit_rate_ratio_isStoppingTime
    (hX : ∀ s t : ℝ≥0, s ≤ t → Measurable[ℱ t] (fun ω => X ω s))
    (hrlc : ∀ ω, SourceRightLocConst (X ω)) (a b : ℝ) :
    IsStoppingTime ℱ (fun ω => sourceHit {s | 0 < s ∧ (X ω s : ℝ) / s ∉ Icc a b}) := by
  refine source_hit_rightOpen_isStoppingTime ℱ X hX hrlc
    (fun s k => 0 < s ∧ (k : ℝ) / s ∉ Icc a b) ?_
  intro ω s ⟨hs0, hs⟩
  have hcont : ContinuousAt (fun u : ℝ≥0 => (X ω s : ℝ) / (u : ℝ)) s := by
    apply ContinuousAt.div continuousAt_const NNReal.continuous_coe.continuousAt
    exact_mod_cast hs0.ne'
  have h1 : ∀ᶠ u : ℝ≥0 in 𝓝 s, (X ω s : ℝ) / (u : ℝ) ∉ Icc a b :=
    hcont.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hs)
  have h2 : ∀ᶠ u : ℝ≥0 in 𝓝 s, 0 < u := Ioi_mem_nhds hs0
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, hrlc ω s] with u hu1 hu2 hu3
  exact ⟨hu2, by rw [hu3]; exact hu1⟩

end Hitting

/-- `S 1_A + T 1_{A^c}` is a stopping time when `A ∈ F_S ∩ F_T`. -/
theorem source_stopping_piecewise_selector {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 m) (S T : Ω → ℝ≥0∞) (hS : IsStoppingTime ℱ S)
    (hT : IsStoppingTime ℱ T) (A : Set Ω)
    (hAS : MeasurableSet[sourcePoissonStoppingSigma ℱ S hS] A)
    (hAT : MeasurableSet[sourcePoissonStoppingSigma ℱ T hT] A) :
    IsStoppingTime ℱ (A.indicator S + Aᶜ.indicator T) := by
  intro t
  have hAc : MeasurableSet[sourcePoissonStoppingSigma ℱ T hT] Aᶜ := hAT.compl
  have he : {ω | (A.indicator S + Aᶜ.indicator T) ω ≤ (t : ℝ≥0∞)} =
      (A ∩ {ω | S ω ≤ (t : ℝ≥0∞)}) ∪ (Aᶜ ∩ {ω | T ω ≤ (t : ℝ≥0∞)}) := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω]
  change MeasurableSet[ℱ t] {ω | (A.indicator S + Aᶜ.indicator T) ω ≤ (t : ℝ≥0∞)}
  rw [he]
  exact (hAS.2 t).union (hAc.2 t)

/-! ## The actual Poisson process -/

theorem source_poisson_adapted {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (s t : ℝ≥0) (hst : s ≤ t) :
    Measurable[sourcePoissonNaturalFiltration E hE t] (fun ω => sourcePoissonIidPath E ω s) :=
  (sourcePoissonIidPath_measurable_naturalPast E s).mono
    ((sourcePoissonNaturalFiltration E hE).mono hst) le_rfl

/-- The source examples, for the raw natural filtration of the actual PPS:
`inf{t≥0 : N_t = n}`, `inf{t≥0 : N_t ≥ at+b}`, `inf{t>0 : N_t/t ∉ [a,b]}`
are stopping times for all real `a,b`, and so is `S1_A+T1_{A^c}` for
stopping times `S,T` and `A ∈ F_S ∩ F_T`. -/
theorem source_poisson_stopping_examples {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) :
    (∀ n : ℕ, IsStoppingTime (sourcePoissonNaturalFiltration E hE)
      (fun ω => sourceHit {s | sourcePoissonIidPath E ω s = n})) ∧
    (∀ a b : ℝ, IsStoppingTime (sourcePoissonNaturalFiltration E hE)
      (fun ω => sourceHit {s | (sourcePoissonIidPath E ω s : ℝ) ≥ a * s + b})) ∧
    (∀ a b : ℝ, IsStoppingTime (sourcePoissonNaturalFiltration E hE)
      (fun ω => sourceHit {s | 0 < s ∧ (sourcePoissonIidPath E ω s : ℝ) / s ∉ Icc a b})) ∧
    (∀ (S T : Ω → ℝ≥0∞) (hS : IsStoppingTime (sourcePoissonNaturalFiltration E hE) S)
      (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) (A : Set Ω),
      MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) S hS] A →
      MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      IsStoppingTime (sourcePoissonNaturalFiltration E hE) (A.indicator S + Aᶜ.indicator T)) := by
  have hX := source_poisson_adapted E hE
  have hr := sourceIidPath_rightLocConst E
  exact ⟨source_hit_value_isStoppingTime _ _ hX hr,
    source_hit_moving_boundary_isStoppingTime _ _ hX hr,
    source_hit_rate_ratio_isStoppingTime _ _ hX hr,
    fun S T hS hT A h1 h2 => source_stopping_piecewise_selector _ S T hS hT A h1 h2⟩

/-! ## Arrival times: almost-sure statements -/

theorem source_arrival_le_iff_count {w : ℕ → ℝ} (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    sourcePoissonArrival w n ≤ t ↔ n ≤ sourcePoissonCount w t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu _).mp rfl
  have hmono := (sourcePoissonArrival_strictMono w hp).monotone
  constructor
  · intro h
    by_contra hlt
    have := hmono (show sourcePoissonCount w t + 1 ≤ n by omega)
    linarith [hb.2]
  · intro h
    exact (hmono h).trans hb.1

/-- Corrected form of the printed claim: almost surely, simultaneously for
all `n,t`, `T_n ≤ t ⟺ N_t ≥ n`, and the hitting time `inf{t≥0 : N_t = n}`
equals `T_n = E_1+⋯+E_n`; hence `{T_n ≤ t}` and `{N_t ≥ n} ∈ F_t` differ
by a null set, and the hitting time is a genuine stopping time of the raw
natural filtration (see `source_poisson_stopping_examples`). -/
theorem source_arrival_hitting_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0),
      (sourcePoissonArrival (fun i => E i ω) n ≤ t ↔ n ≤ sourcePoissonIidPath E ω t)) ∧
    (∀ᵐ ω ∂P, ∀ n : ℕ, sourceHit {s | sourcePoissonIidPath E ω s = n} =
      ENNReal.ofReal (sourcePoissonArrival (fun i => E i ω) n)) ∧
    (∀ (n : ℕ) (t : ℝ≥0), {ω | sourcePoissonArrival (fun i => E i ω) n ≤ t} =ᵐ[P]
      {ω | n ≤ sourcePoissonIidPath E ω t}) := by
  have h1 : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0),
      (sourcePoissonArrival (fun i => E i ω) n ≤ t ↔ n ≤ sourcePoissonIidPath E ω t) := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw n t
    exact source_arrival_le_iff_count hw.1 hw.2 t t.prop n
  refine ⟨h1, ?_, fun n t => ?_⟩
  · filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw n
    set w : ℕ → ℝ := fun i => E i ω
    have hn0 : 0 ≤ sourcePoissonArrival w n := by
      have h := (sourcePoissonArrival_strictMono w hw.1).monotone (Nat.zero_le n)
      simpa [sourcePoissonArrival] using h
    apply le_antisymm
    · have hmem : (sourcePoissonArrival w n).toNNReal ∈
          {s | sourcePoissonIidPath E ω s = n} := by
        show sourcePoissonCount w ((sourcePoissonArrival w n).toNNReal : ℝ) = n
        rw [Real.coe_toNNReal _ hn0]
        exact sourcePoissonCount_at_arrival w hw.1 hw.2 n
      refine (biInf_le (fun s : ℝ≥0 => (s : ℝ≥0∞)) hmem).trans ?_
      rw [ENNReal.ofReal]
    · refine le_iInf₂ fun s hs => ?_
      have hb := (sourcePoissonCount_eq_iff_bracket w s s.prop hw.1 hw.2 n).mp hs
      rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
      simpa using hb.1
  · filter_upwards [h1] with ω hω
    exact propext (hω n t)

/-! ## Labelled counterexample: the literal claim on the canonical clock space -/

/-- Canonical clock model: waits are the coordinates of `ℕ → ℝ` under the
infinite product of `Exp(λ)`. -/
def sourceCanonicalWait (i : ℕ) (w : ℕ → ℝ) : ℝ := w i

theorem measurable_sourceCanonicalWait (i : ℕ) : Measurable (sourceCanonicalWait i) :=
  measurable_pi_apply i

/-- The null exceptional outcome with all waits equal to zero. -/
def sourceZeroWaits : ℕ → ℝ := fun _ => 0

/-- A regular outcome with all waits equal to five. -/
def sourceFiveWaits : ℕ → ℝ := fun _ => 5

theorem sourcePoissonCount_eq_zero_of {w : ℕ → ℝ} {t : ℝ}
    (h : t < sourcePoissonArrival w 1 ∨ ∀ k, ¬ t < sourcePoissonArrival w (k+1)) :
    sourcePoissonCount w t = 0 := by
  classical
  let p : ℕ → Prop := fun j => t < sourcePoissonArrival w (j+1) ∨
    (j = 0 ∧ ∀ k, ¬ t < sourcePoissonArrival w (k+1))
  have hex : ∃ j, p j := by
    rcases h with h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  have hcount : sourcePoissonCount w t = Nat.find hex := by
    unfold sourcePoissonCount
    apply Nat.find_congr'
    intro j
    rfl
  rw [hcount, Nat.find_eq_zero]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

theorem sourceZeroWaits_count (t : ℝ) (ht : 0 ≤ t) : sourcePoissonCount sourceZeroWaits t = 0 := by
  apply sourcePoissonCount_eq_zero_of
  right
  intro k hk
  simp [sourcePoissonArrival, sourceZeroWaits] at hk
  linarith

theorem sourceFiveWaits_count (t : ℝ) (ht : t < 5) : sourcePoissonCount sourceFiveWaits t = 0 := by
  apply sourcePoissonCount_eq_zero_of
  left
  simpa [sourcePoissonArrival, sourceFiveWaits] using ht

/-- The two outcomes have the same observed past up to time `1`, so no event
of the raw natural past `F_s`, `s ≤ 1`, separates them. -/
theorem source_canonical_past_not_separating (s : ℝ≥0) (hs : s ≤ 1)
    (A : Set (ℕ → ℝ)) (hA : MeasurableSet[sourcePoissonIidPastSigma sourceCanonicalWait s] A) :
    sourceZeroWaits ∈ A ↔ sourceFiveWaits ∈ A := by
  rw [sourcePoissonIidPastSigma_eq] at hA
  obtain ⟨B, -, rfl⟩ := hA
  have hpast : sourcePoissonIidPast sourceCanonicalWait s sourceZeroWaits =
      sourcePoissonIidPast sourceCanonicalWait s sourceFiveWaits := by
    funext u
    have hu : (u.val : ℝ) ≤ 1 := by exact_mod_cast u.prop.trans hs
    show sourcePoissonCount sourceZeroWaits u.val = sourcePoissonCount sourceFiveWaits u.val
    exact (sourceZeroWaits_count _ (by positivity)).trans (sourceFiveWaits_count _ (by linarith)).symm
  simp only [mem_preimage, hpast]

/-- **Counterexample (false literal claim).** On the canonical clock space,
which satisfies every hypothesis (measurable iid `Exp(λ)` waits), the literal
identity `{T_1 ≤ 1} = {N_1 ≥ 1}` fails, `{T_1 ≤ 1} ∉ F_1` for the raw
natural filtration, and the arrival time `T_1 = E_1` is not a stopping time.
The obstruction is the single null outcome with all waits zero. -/
theorem source_arrival_stopping_counterexample (rate : ℝ) (hr : 0 < rate) :
    (∀ i, HasLaw (sourceCanonicalWait i) (expMeasure rate) (sourcePoissonWaitLaw rate)) ∧
    iIndepFun sourceCanonicalWait (sourcePoissonWaitLaw rate) ∧
    {w | sourcePoissonArrival (fun i => sourceCanonicalWait i w) 1 ≤ (1 : ℝ≥0)} ≠
      {w | 1 ≤ sourcePoissonIidPath sourceCanonicalWait w 1} ∧
    ¬ MeasurableSet[sourcePoissonNaturalFiltration sourceCanonicalWait
        measurable_sourceCanonicalWait 1]
      {w | sourcePoissonArrival (fun i => sourceCanonicalWait i w) 1 ≤ (1 : ℝ≥0)} ∧
    ¬ IsStoppingTime (sourcePoissonNaturalFiltration sourceCanonicalWait
        measurable_sourceCanonicalWait)
      (fun w => ENNReal.ofReal (sourcePoissonArrival (fun i => sourceCanonicalWait i w) 1)) := by
  have hz : sourcePoissonArrival (fun i => sourceCanonicalWait i sourceZeroWaits) 1 = 0 := by
    simp [sourcePoissonArrival, sourceCanonicalWait, sourceZeroWaits]
  have hf : sourcePoissonArrival (fun i => sourceCanonicalWait i sourceFiveWaits) 1 = 5 := by
    simp [sourcePoissonArrival, sourceCanonicalWait, sourceFiveWaits]
  refine ⟨sourcePoissonWaitLaw_coordinate_law rate hr, sourcePoissonWaitLaw_independent rate hr,
    ?_, ?_, ?_⟩
  · intro heq
    have hmem : sourceZeroWaits ∈
        {w | sourcePoissonArrival (fun i => sourceCanonicalWait i w) 1 ≤ (1 : ℝ≥0)} := by
      simp only [mem_ofPred_eq, hz]; norm_num
    rw [heq] at hmem
    have h0 : sourcePoissonIidPath sourceCanonicalWait sourceZeroWaits 1 = 0 :=
      sourceZeroWaits_count _ (by norm_num)
    simp only [mem_ofPred_eq, h0] at hmem
    omega
  · intro hmeas
    have h := source_canonical_past_not_separating 1 le_rfl _ hmeas
    simp only [mem_ofPred_eq, hz, hf] at h
    norm_num at h
  · intro hst
    have hmeas := hst 1
    have h := source_canonical_past_not_separating 1 le_rfl _ hmeas
    simp only [mem_ofPred_eq, hz, hf] at h
    have h5 : ENNReal.ofReal 5 ≤ ((1 : ℝ≥0) : ℝ≥0∞) := h.mp (by rw [ENNReal.ofReal_zero]; exact bot_le)
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at h5
    norm_num at h5

end ProSto.Poisson
