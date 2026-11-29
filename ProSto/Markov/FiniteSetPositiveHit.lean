import ProSto.Markov.ActualPositiveHitStoppingTime

/-! `critrecpos`, ch-markov.tex:2011–2051: the literal first strictly positive
hit of a set. This stage derives the pathwise and stopping-time facts needed
for the trace construction. No recurrence or Markov assumption is required. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The least positive visit to F, with none representing infinity. -/
def actualFirstPositiveSetHit {E : Type*} (F : Set E) (ω : ℕ → E) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, 0 < n ∧ ω n ∈ F then some (Nat.find h) else none

/-- Every finite hit is positive, belongs to the set, and has no earlier positive hit. -/
theorem actualFirstPositiveSetHit_spec {E : Type*} (F : Set E) (ω : ℕ → E) :
    match actualFirstPositiveSetHit F ω with
    | none => ∀ n, 0 < n → ω n ∉ F
    | some t => 0 < t ∧ ω t ∈ F ∧ ∀ k, 0 < k → k < t → ω k ∉ F := by
  classical
  unfold actualFirstPositiveSetHit
  split_ifs with h
  · exact ⟨(Nat.find_spec h).1,(Nat.find_spec h).2,
      fun k hk hkt hx => Nat.find_min h hkt ⟨hk,hx⟩⟩
  · intro n hn hx
    exact h ⟨n,hn,hx⟩

theorem actualFirstPositiveSetHit_isSome_iff {E : Type*} (F : Set E) (ω : ℕ → E) :
    (∃ t, actualFirstPositiveSetHit F ω=some t) ↔ ∃ n : ℕ,0<n ∧ ω n∈F := by
  classical
  unfold actualFirstPositiveSetHit
  split_ifs with h <;> simp [h]

/-- Exact finite-hit characterization, including the strict positive convention. -/
theorem actualFirstPositiveSetHit_eq_some_iff {E : Type*} (F : Set E) (ω : ℕ → E) (t : ℕ) :
    actualFirstPositiveSetHit F ω=some t ↔
      0<t ∧ ω t∈F ∧ ∀ k,0<k → k<t → ω k∉F := by
  constructor
  · intro ht
    have h := actualFirstPositiveSetHit_spec F ω
    rwa [ht] at h
  · intro h
    obtain ⟨s,hs⟩ := (actualFirstPositiveSetHit_isSome_iff F ω).mpr ⟨t,h.1,h.2.1⟩
    have hh := actualFirstPositiveSetHit_spec F ω
    rw [hs] at hh
    have he : s=t := by
      apply le_antisymm
      · by_contra hnot
        exact hh.2.2 t h.1 (by omega) h.2.1
      · by_contra hnot
        exact h.2.2 s hh.1 (by omega) hh.2.1
    simpa [he] using hs

/-- Survival through n is a finite observed-prefix condition. -/
theorem before_actualFirstPositiveSetHit_iff {E : Type*} (F : Set E) (ω : ℕ → E) (n : ℕ) :
    beforeReturnTime (actualFirstPositiveSetHit F) n ω ↔
      ∀ k : ℕ,0<k → k≤n → ω k∉F := by
  classical
  unfold beforeReturnTime actualFirstPositiveSetHit
  split_ifs with h
  · change n<Nat.find h ↔ _
    constructor
    · intro hn k hk hkn hx
      exact Nat.find_min h (lt_of_le_of_lt hkn hn) ⟨hk,hx⟩
    · intro hn
      by_contra hle
      exact hn _ (Nat.find_spec h).1 (by omega) (Nat.find_spec h).2
  · simp only [true_iff]
    intro k hk _ hx
    exact h ⟨k,hk,hx⟩

/-- On singleton sets this is the existing actual first-positive hit. -/
theorem actualFirstPositiveSetHit_singleton {E : Type*} (x : E) :
    actualFirstPositiveSetHit {x}=actualFirstReturn x := by
  classical
  funext ω
  simp only [actualFirstPositiveSetHit,actualFirstReturn,Set.mem_singleton_iff]

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem measurableSet_before_actualFirstPositiveSetHit (F : Set E) (n : ℕ) :
    MeasurableSet {ω : ℕ → E | beforeReturnTime (actualFirstPositiveSetHit F) n ω} := by
  have he : {ω : ℕ → E | beforeReturnTime (actualFirstPositiveSetHit F) n ω}=
      ⋂ k : ℕ,⋂ (_ : 0<k),⋂ (_ : k≤n),{ω | ω k∉F} := by
    ext ω
    simp only [Set.mem_ofPred_eq,before_actualFirstPositiveSetHit_iff,Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
      ((Set.to_countable F).measurableSet.preimage (measurable_pi_apply k)).compl

/-- WithTop representation for the source natural-filtration stopping theorem. -/
def actualPositiveSetHitTime (F : Set E) (ω : ℕ → E) : WithTop ℕ :=
  match actualFirstPositiveSetHit F ω with
  | none => ⊤
  | some t => t

theorem actualPositiveSetHitTime_le_iff (F : Set E) (ω : ℕ → E) (n : ℕ) :
    actualPositiveSetHitTime F ω≤(n : WithTop ℕ) ↔
      ∃ k : ℕ,0<k ∧ k≤n ∧ ω k∈F := by
  have he : actualPositiveSetHitTime F ω≤(n : WithTop ℕ) ↔
      ¬beforeReturnTime (actualFirstPositiveSetHit F) n ω := by
    cases h : actualFirstPositiveSetHit F ω <;>
      simp [actualPositiveSetHitTime,beforeReturnTime,h,not_lt]
  rw [he,before_actualFirstPositiveSetHit_iff]
  push Not
  rfl

/-- The stopping property is derived from the literal finite-prefix event. -/
theorem actualPositiveSetHitTime_isStoppingTime (F : Set E) :
    IsStoppingTime (constructCmNaturalPathFiltration (E := E)) (actualPositiveSetHitTime F) := by
  intro n
  change MeasurableSet[MeasurableSpace.comap
    (ProSto.Poisson.nonExplosionPathPrefixE n) MeasurableSpace.pi]
      {ω : ℕ → E | actualPositiveSetHitTime F ω≤(n : WithTop ℕ)}
  rw [MeasurableSpace.measurableSet_comap]
  let C : Set (Fin (n+1) → E) := {a | ∃ k : Fin (n+1),0<k.val ∧ a k∈F}
  refine ⟨C,(Set.to_countable C).measurableSet,?_⟩
  ext ω
  change (∃ k : Fin (n+1),0<k.val ∧ ω k.val∈F) ↔
    actualPositiveSetHitTime F ω≤(n : WithTop ℕ)
  rw [actualPositiveSetHitTime_le_iff]
  constructor
  · rintro ⟨k,hk,hF⟩
    exact ⟨k.val,hk,by omega,hF⟩
  · rintro ⟨k,hk,hkn,hF⟩
    exact ⟨⟨k,by omega⟩,hk,hF⟩

/-- The actual source expectation E^x(T*_F), without clipping infinity. -/
def canonicalMeanPositiveSetHit (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (F : Set E) (x : E) : ℝ≥0∞ :=
  ∫⁻ ω,optionNatToENNReal (actualFirstPositiveSetHit F ω)
    ∂(canonicalSourceLawFrom K hK x).measure

/-- Finiteness of the original expected positive hit forces an actual finite hit almost surely. -/
theorem canonical_positiveSetHit_ae_of_mean_lt_top (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (F : Set E) (x : E)
    (hm : canonicalMeanPositiveSetHit K hK F x<⊤) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ t,actualFirstPositiveSetHit F ω=some t := by
  classical
  have hmeas : Measurable (returnTimeCount (actualFirstPositiveSetHit F)) := by
    unfold returnTimeCount
    exact Measurable.tsum fun n => Measurable.ite
      (measurableSet_before_actualFirstPositiveSetHit F n) measurable_const measurable_const
  have he : (∫⁻ ω,returnTimeCount (actualFirstPositiveSetHit F) ω
      ∂(canonicalSourceLawFrom K hK x).measure)=canonicalMeanPositiveSetHit K hK F x :=
    expectedReturnDuration_eq_lintegral_optionNatToENNReal _ _
  have hf := ae_lt_top hmeas (he ▸ hm.ne)
  filter_upwards [hf] with ω hω
  cases ht : actualFirstPositiveSetHit F ω with
  | none =>
    have htop : returnTimeCount (actualFirstPositiveSetHit F) ω=⊤ := by
      simp [returnTimeCount,beforeReturnTime,ht]
    exact ((ne_of_lt hω) htop).elim
  | some t => exact ⟨t,rfl⟩

end ProSto.Markov
