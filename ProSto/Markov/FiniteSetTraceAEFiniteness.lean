import ProSto.Markov.FiniteSetTraceStoppedHistory
import ProSto.Markov.FiniteSetTraceTransition

/-! `critrecpos`: the original finite excursion means imply that every
successive observed return is finite on one probability-one set. The proof
uses the actual strong-Markov shifted law, rather than assuming recurrence
of the observed trace. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- At any actual natural stopping time ending in F almost surely, the next
positive F excursion is finite almost surely under the original assumptions. -/
theorem canonical_positiveSetHit_after_stopping_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : E)
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (hfinite : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,
      ∃ t : ℕ,T ω=(t : WithTop ℕ) ∧ ω t∈F) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,
      ∃ u,actualFirstPositiveSetHit F (constructCmRandomTimeShift T root ω)=some u := by
  let S := finiteSetCanonicalSourceProcess K hK root
  have hTS : IsStoppingTime (sourceMarkovProcessFiltration S) T := hT
  let B : Set (ℕ → E) := {ω | ∃ u,actualFirstPositiveSetHit F ω=some u}
  have hB : MeasurableSet B := by
    rw [show B=(⋃ y : F,positiveSetHitEndpoint F y) from (positiveSetHitEndpoint_iUnion F).symm]
    exact MeasurableSet.iUnion fun y => positiveSetHitEndpoint_measurable F y
  have hy (y : F) : ∀ᵐ ω ∂S.measure,
      ω∈sourceMarkovEndpointEvent S T y → constructCmRandomTimeShift T root ω∈B := by
    let H := sourceMarkovEndpointEvent S T y
    have hH : MeasurableSet H := sourceMarkovEndpointEvent_measurable S T hTS y
    have hBy : (canonicalSourceLawFrom K hK y).measure Bᶜ=0 := by
      exact ae_iff.mp (canonical_positiveSetHit_ae_of_mean_lt_top K hK F y (hmean y y.prop))
    have hmap := sourceMarkov_unnormalized_stopped_image S T hTS y Set.univ MeasurableSet.univ
    change Measure.map (constructCmRandomTimeShift T y) (S.measure.restrict H)=
      S.measure H • (canonicalSourceLawFrom K hK y).measure at hmap
    have hm : (S.measure.restrict H) ((constructCmRandomTimeShift T y) ⁻¹' Bᶜ)=0 := by
      rw [← Measure.map_apply (measurable_constructCmRandomTimeShift T hT y) hB.compl,
        hmap,Measure.smul_apply,hBy,smul_zero]
    have hb : ∀ᵐ ω ∂S.measure.restrict H,constructCmRandomTimeShift T y ω∈B :=
      ae_iff.mpr hm
    have hi := (ae_restrict_iff' hH).mp hb
    filter_upwards [hi] with ω hω hmem
    have hf : ∃ t : ℕ,T ω=(t : WithTop ℕ) ∧ ω t=y := by
      simpa only [H,sourceMarkovEndpointEvent,generalPathStoppedAtEndpoint,
        generalPathFiniteStoppedEndpoint,Set.univ_inter,Set.mem_iUnion,Set.mem_ofPred_eq,
        S,finiteSetCanonicalSourceProcess,id_eq] using hmem
    obtain ⟨t,ht,_⟩ := hf
    have he : constructCmRandomTimeShift T root ω=constructCmRandomTimeShift T y ω := by
      funext n
      simp only [constructCmRandomTimeShift,ht]
    rw [he]
    exact hω hmem
  have hall : ∀ᵐ ω ∂S.measure,∀ y : F,
      ω∈sourceMarkovEndpointEvent S T y → constructCmRandomTimeShift T root ω∈B :=
    ae_all_iff.mpr hy
  filter_upwards [hfinite,hall] with ω hf ha
  obtain ⟨t,ht,htF⟩ := hf
  let y : F := ⟨ω t,htF⟩
  apply ha y
  change ω∈Set.univ ∩ ⋃ s : ℕ,{z | T z=(s : WithTop ℕ) ∧ z s=y.val}
  exact ⟨Set.mem_univ _,Set.mem_iUnion.mpr ⟨t,ht,rfl⟩⟩

/-- All actual successive F-return times are finite and end in F on a single
probability-one event, including the initial time zero. -/
theorem canonical_successiveSetReturns_finite_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,∀ k : ℕ,
      ∃ t,actualSuccessiveSetReturn F k ω=some t ∧ ω t∈F := by
  have hk (k : ℕ) : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,
      ∃ t,actualSuccessiveSetReturn F k ω=some t ∧ ω t∈F := by
    induction k with
    | zero =>
      letI := (canonicalSourceLawFrom K hK root).probability
      have hzero : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,ω 0=root.val := by
        apply (mem_ae_iff_prob_eq_one
          ((measurableSet_singleton root.val).preimage (measurable_pi_apply 0))).mpr
        change (canonicalSourceLawFrom K hK root).measure {ω | ω 0=root.val}=1
        rw [(canonicalSourceLawFrom K hK root).initial_atom,
          canonicalSourceLawFrom_initial_self K hK root]
      filter_upwards [hzero] with ω hω
      exact ⟨0,actualSuccessiveSetReturn_zero F ω,by rw [hω]; exact root.prop⟩
    | succ k ih =>
      have hf : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,
          ∃ t : ℕ,actualSuccessiveSetReturnTime F k ω=(t : WithTop ℕ) ∧ ω t∈F := by
        filter_upwards [ih] with ω hω
        obtain ⟨t,ht,htF⟩ := hω
        exact ⟨t,by simp only [actualSuccessiveSetReturnTime,ht],htF⟩
      have hnext := canonical_positiveSetHit_after_stopping_ae K hK F hmean root
        (actualSuccessiveSetReturnTime F k) (actualSuccessiveSetReturnTime_isStoppingTime F k) hf
      filter_upwards [ih,hnext] with ω hω hn
      obtain ⟨t,ht,htF⟩ := hω
      obtain ⟨u,hu⟩ := hn
      have he : constructCmRandomTimeShift (actualSuccessiveSetReturnTime F k) root ω=
          fun i => ω (t+i) := by
        funext i
        simp [constructCmRandomTimeShift,actualSuccessiveSetReturnTime,ht]
      rw [he] at hu
      have hs := (actualFirstPositiveSetHit_eq_some_iff F (fun i => ω (t+i)) u).mp hu
      refine ⟨t+u,?_,hs.2.1⟩
      simpa only [hu,Option.map_some] using actualSuccessiveSetReturn_step F k t ω ht
  exact ae_all_iff.mpr hk

end ProSto.Markov
