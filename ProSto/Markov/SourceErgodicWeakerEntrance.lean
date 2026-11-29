import ProSto.Markov.ErgoretFullSourceTheorem
import ProSto.Markov.SourceMarkovInitialEventMixture

/-! The frequency lemma when an arbitrary initial law reaches a recurrent target almost surely. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] [MeasurableSpace Ω]

private theorem occupation_ae_of_supported_starts (S : SourceMarkovProcess Ω E)
    (x : E) (p : (ℕ → E) → Prop)
    (h : ∀ y, S.initialLaw y ≠ 0 →
      ∀ᵐ w ∂(canonicalSourceLawFrom S.transition S.transition_row_sum y).measure, p w) :
    ∀ᵐ ω ∂S.measure, p (S.trajectory ω) := by
  have hpos : ∀ᵐ ω ∂S.measure, ∀ y, S.trajectory ω 0 = y → S.initialLaw y ≠ 0 := by
    apply ae_all_iff.mpr
    intro y
    by_cases hy : S.initialLaw y = 0
    · have hzero := (S.initial_atom y).trans hy
      have hn : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ≠ y := by
        simpa only [ae_iff,not_not] using hzero
      exact hn.mono fun _ hh he => (hh he).elim
    · exact ae_of_all _ fun _ _ => hy
  have hcond := sourceMarkov_ae_of_canonical_all_starts S x (fun w => S.initialLaw (w 0) ≠ 0 → p w) (by
    intro y
    let L := canonicalSourceLawFrom S.transition S.transition_row_sum y
    let _ := L.probability
    have hs : ∀ᵐ w ∂L.measure, w 0 = y := by
      apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton y).preimage (measurable_pi_apply 0))).mpr
      exact (L.initial_atom y).trans (canonicalSourceLawFrom_initial_self _ _ y)
    by_cases hy : S.initialLaw y = 0
    · exact hs.mono fun w h0 hn => (hn (h0 ▸ hy)).elim
    · exact (h y hy).mono fun _ hh _ => hh)
  filter_upwards [hcond,hpos] with ω hc hp
  exact hc (hp _ rfl)

/-- No global irreducibility is required once the target is recurrent and the
actual initial law almost surely reaches it. Support in its class suffices. -/
theorem ergodic_frequency_of_actual_entrance (S : SourceMarkovProcess Ω E) (x : E)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    let H := firstHitAtYEvent (actualFirstReturn x) x
    let Q := S.measure (S.trajectory ⁻¹' H)
    ((∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∈ sourceCommunicationClass S.transition x) → Q = 1) ∧
    (Q = 1 → ∀ᵐ ω ∂S.measure, Tendsto (fun n =>
      (singletonVisitCount x (S.trajectory ω) n : ℝ)/n) atTop
        (𝓝 ((canonicalMeanReturnTime S.transition S.transition_row_sum x)⁻¹).toReal)) := by
  intro H Q
  let _ := S.probability
  have hH : MeasurableSet H := firstHitAtYEvent_measurable _ x actualFirstReturn_isFirstHitFamily
  have hC : MeasurableSet (S.trajectory ⁻¹' H) := hH.preimage S.measurable_trajectory
  constructor
  · intro hclass
    apply (mem_ae_iff_prob_eq_one hC).mp
    apply occupation_ae_of_supported_starts S x (fun w => w ∈ H)
    intro y hy
    have hcy : y ∈ sourceCommunicationClass S.transition x := by
      by_contra hn
      have hzero : S.measure {ω | S.trajectory ω 0 = y} = 0 := by
        apply measure_mono_null _ (ae_iff.mp hclass)
        intro ω he
        exact fun hc => hn (he ▸ hc)
      exact hy ((S.initial_atom y).symm.trans hzero)
    let P := canonicalSourceLawFrom S.transition S.transition_row_sum y
    let _ := P.probability
    apply (mem_ae_iff_prob_eq_one hH).mpr
    rcases hcy with rfl | ⟨hxy,_⟩
    · exact hr
    · exact sourceStateRecurrent_reachable_hits_back _ _ hr hxy
  · intro hh
    have hnull : S.measure (S.trajectory ⁻¹' Hᶜ) = 0 :=
      (prob_compl_eq_zero_iff hC).mpr hh
    rw [sourceMarkov_initial_event_mixture S x Hᶜ hH.compl] at hnull
    apply occupation_ae_of_supported_starts S x
      (fun w => Tendsto (fun n => (singletonVisitCount x w n : ℝ)/n) atTop _)
    intro y hy
    let P := canonicalSourceLawFrom S.transition S.transition_row_sum y
    let _ := P.probability
    have hz : P.measure Hᶜ = 0 := (mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp hnull y)).resolve_left hy
    exact canonical_recurrent_occupation_frequency_of_hits _ _ x y hr ((prob_compl_eq_zero_iff hH).mp hz)

/-- A transient target or almost-sure entrance to a recurrent target suffices
for the frequency formula on the original process. -/
theorem ergodic_frequency_without_irreducibility (S : SourceMarkovProcess Ω E) (x : E)
    (h : sourceStateTransient S.transition S.transition_row_sum x ∨
      sourceStateRecurrent S.transition S.transition_row_sum x ∧
        S.measure (S.trajectory ⁻¹' firstHitAtYEvent (actualFirstReturn x) x) = 1) :
    ∀ᵐ ω ∂S.measure, Tendsto (fun n =>
      (singletonVisitCount x (S.trajectory ω) n : ℝ) / n) atTop
        (𝓝 ((canonicalMeanReturnTime S.transition S.transition_row_sum x)⁻¹).toReal) := by
  rcases h with ht | ⟨hr,hh⟩
  · exact sourceMarkov_ae_of_canonical_all_starts S x _
      (fun y => canonical_transient_state_occupation_frequency _ _ x y ht)
  · exact (ergodic_frequency_of_actual_entrance S x hr).2 hh

end ProSto.Markov
