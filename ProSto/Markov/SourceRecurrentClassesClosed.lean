import ProSto.Markov.SourceRecurrentReachability

/-! Actual closedness of recurrent source classes: positive powers cannot
leave the class, and the actual canonical trajectory therefore stays inside
simultaneously at every time, including zero. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Actual first strictly positive entrance into a set, with infinity on no hit. -/
def sourcePositiveSetHit (F : Set E) (ω : ℕ → E) : WithTop ℕ :=
  if h : ∃ n : ℕ,0<n ∧ ω n∈F then (Nat.find h : WithTop ℕ) else ⊤

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
theorem sourcePositiveSetHit_lt_top_iff (F : Set E) (ω : ℕ → E) :
    sourcePositiveSetHit F ω<⊤ ↔ ∃ n : ℕ,0<n ∧ ω n∈F := by
  unfold sourcePositiveSetHit
  split_ifs with h <;> simp [h]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
/-- Its finite value is the least positive entrance, preserving the source
T* convention and excluding a time-zero membership as an entrance. -/
theorem sourcePositiveSetHit_eq_coe_iff (F : Set E) (ω : ℕ → E) (n : ℕ) :
    sourcePositiveSetHit F ω=(n : WithTop ℕ) ↔
      0<n ∧ ω n∈F ∧ ∀ k,0<k → k<n → ω k∉F := by
  unfold sourcePositiveSetHit
  split_ifs with h
  · simp only [Nat.cast_withTop,WithTop.coe_inj]
    rw [Nat.find_eq_iff h]
    constructor
    · rintro ⟨⟨hn,hF⟩,hmin⟩
      exact ⟨hn,hF,fun k hk hkn hFk => hmin k hkn ⟨hk,hFk⟩⟩
    · rintro ⟨hn,hF,hmin⟩
      exact ⟨⟨hn,hF⟩,fun k hkn hk => hmin k hk.1 hkn hk.2⟩
  · simp only [Nat.cast_withTop,WithTop.top_ne_coe,false_iff,not_and]
    intro hn hF
    exact (h ⟨n,hn,hF⟩).elim

omit [DecidableEq E] in
/-- The source finite positive-set-entrance event is measurable. -/
theorem measurableSet_sourcePositiveSetHit_finite (F : Set E) :
    MeasurableSet {ω : ℕ → E | sourcePositiveSetHit F ω<⊤} := by
  have he : {ω : ℕ → E | sourcePositiveSetHit F ω<⊤} =
      ⋃ n : ℕ,{ω : ℕ → E | 0<n ∧ ω n∈F} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,sourcePositiveSetHit_lt_top_iff]
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : 0<n
  · simp only [hn,true_and]
    change MeasurableSet ((fun ω : ℕ → E => ω n) ⁻¹' F)
    exact (Set.to_countable F).measurableSet.preimage (measurable_pi_apply n)
  · simp only [hn,false_and]
    exact MeasurableSet.empty

/-- Source closedness in terms of the actual positive entrance time into the
complement, rather than an assumed zero support condition. -/
def sourceKernelClassClosed (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (C : Set E) : Prop :=
  ∀ z∈C,(canonicalSourceLawFrom K hK z).measure {ω | sourcePositiveSetHit Cᶜ ω<⊤}=0

/-- A reachable state from a recurrent class has an actual return path back
by the preceding strong-Markov argument. -/
theorem sourceRecurrentClass_power_stays (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (z : E) (hz : z∈sourceCommunicationClass K x) (n : ℕ) (y : E)
    (hpos : 0<countableKernelPower K n z y) : y∈sourceCommunicationClass K x := by
  by_cases hn : n=0
  · subst n
    by_cases hzy : z=y
    · exact hzy ▸ hz
    · simp [countableKernelPower,hzy] at hpos
  · have hzy : sourceKernelLeads K z y := ⟨n,Nat.pos_of_ne_zero hn,hpos⟩
    have hzrec := (sourceStateRecurrent_iff_communicates K hK hz).mp hx
    have hback := sourceStateRecurrent_reachable_hits_back K hK hzrec hzy
    have hyz : sourceKernelLeads K y z :=
      (canonicalReturnProbability_pos_iff_leads K hK y z).mp (by rw [hback]; exact zero_lt_one)
    exact sourceKernelCommunicates_trans K hz (Or.inr ⟨hzy,hyz⟩)

/-- No exceptional path is silently asserted to stay: the simultaneous
all-time statement is derived almost surely from the actual marginals. -/
theorem sourceRecurrentClass_stays_ae (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (z : E) (hz : z∈sourceCommunicationClass K x) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK z).measure,∀ n,ω n∈sourceCommunicationClass K x := by
  apply ae_all_iff.mpr
  intro n
  have hatom (y : E) : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK z).measure,
      ω n=y → y∈sourceCommunicationClass K x := by
    by_cases hy : y∈sourceCommunicationClass K x
    · exact ae_of_all _ (fun _ _ => hy)
    · have hzero : (canonicalSourceLawFrom K hK z).measure {ω | ω n=y}=0 := by
        rw [canonicalSourceLawFrom_marginal K hK]
        exact le_antisymm (le_of_not_gt (fun hpos => hy
          (sourceRecurrentClass_power_stays K hK x hx z hz n y hpos))) bot_le
      have hnot : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK z).measure,ω n≠y := by
        rw [ae_iff]
        simpa only [not_not] using hzero
      filter_upwards [hnot] with ω hω heq
      exact (hω heq).elim
  have hall := ae_all_iff.mpr hatom
  filter_upwards [hall] with ω hω
  exact hω (ω n) rfl

theorem sourceRecurrentClass_closed (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) :
    sourceKernelClassClosed K hK (sourceCommunicationClass K x) := by
  intro z hz
  have ha : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK z).measure,
      ¬sourcePositiveSetHit (sourceCommunicationClass K x)ᶜ ω<⊤ := by
    filter_upwards [sourceRecurrentClass_stays_ae K hK x hx z hz] with ω hω hn
    obtain ⟨n,_,hn⟩ := (sourcePositiveSetHit_lt_top_iff _ ω).mp hn
    exact hn (hω n)
  rw [ae_iff] at ha
  simpa only [not_not] using ha

end ProSto.Markov
