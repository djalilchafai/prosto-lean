import ProSto.Markov.FiniteSetPositiveRecurrenceFullSourceTheorem
import ProSto.Markov.SourcePositiveNullInvariantMeasures
import ProSto.Markov.SourceIidGeometricReturnTime
import ProSto.Markov.FiniteSourceRecurrentCapture

/-! Return-time calculations and invariant measures, French Markov lines 1970–1982. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem finite_set_means_determine_invariant_law (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (hi : ∀ x y,sourceKernelLeads K x y) (F : Set E) (hF : F.Finite) (hne : F.Nonempty)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hr F y<⊤) :
    (∀ x, chapterPositiveRecurrent K hr x) ∧
    (∃! π : Measure E, IsProbabilityMeasure π ∧ chapterInvariantMeasure K π) ∧
    ∀ π : Measure E, IsProbabilityMeasure π → chapterInvariantMeasure K π →
      ∀ x, π {x}=(canonicalMeanReturnTime K hr x)⁻¹ := by
  obtain ⟨hc,ht⟩ := critrecpos_full_source_theorem K hr hi F hF hne hmean
  obtain ⟨x,hx⟩ := hne
  rcases (positive_null_invariant_measure_dichotomy K hr hi hc x).2 with h|h
  · exact ⟨h.1,h.2.2⟩
  · exact ((ht x).ne (h.1 x).2).elim

/-- A full-support iid kernel: the mean is computed by summing actual
survival probabilities before its use in the reciprocal invariant weights. -/
theorem iid_mean_by_survival_series (p : E → ℝ≥0∞) (hs : ∑' y,p y=1) (hp : ∀ x,0<p x) :
    let K := iidProbabilityKernel p
    let hr := iidProbabilityKernel_row_sum p hs
    let T := canonicalMeanReturnTime K hr
    (∀ x n,(canonicalSourceLawFrom K hr x).measure {ω | beforeReturnTime (actualFirstReturn x) n ω}
      =(1-p x)^n) ∧ (∀ x,T x=∑' n : ℕ,(1-p x)^n) ∧ (∀ x,T x=(p x)⁻¹ ∧ (T x)⁻¹=p x) ∧
      InvariantENNWeight K (fun x => (T x)⁻¹) ∧ (∑' x,(T x)⁻¹)=1 := by
  classical
  intro K hr T
  have surv (x : E) (n : ℕ) : (canonicalSourceLawFrom K hr x).measure
      {ω | beforeReturnTime (actualFirstReturn x) n ω}=(1-p x)^n := by
    let L := canonicalSourceLawFrom K hr x
    letI := L.probability
    let A := fun n => {ω | beforeReturnTime (actualFirstReturn x) n ω}
    change L.measure (A n)=_
    induction n with
    | zero =>
      have he : A 0=univ := by ext; simp [A,before_actualFirstReturn_iff]; omega
      simp [he]
    | succ n ih =>
      let B := {ω | actualPositiveHitTime x ω=((n+1:ℕ):WithTop ℕ)}
      have hA (k : ℕ) (ω : ℕ → E) : ω∈A k ↔ (k : WithTop ℕ)<actualPositiveHitTime x ω := by
        change beforeReturnTime (actualFirstReturn x) k ω ↔ _
        rw [←not_le,actualPositiveHitTime_le_iff_not_before,not_not]
      have hm : MeasurableSet B := (actualPositiveHitTime_isStoppingTime x).measurable'
        (measurableSet_singleton _)
      have ss : B⊆A n := by
        intro ω hω
        rw [hA,show actualPositiveHitTime x ω=_ from hω]
        exact WithTop.coe_lt_coe.mpr n.lt_succ_self
      have sd : A (n+1)=A n \ B := by
        ext ω
        simp only [mem_sdiff,hA,B,mem_ofPred_eq]
        cases h : actualPositiveHitTime x ω with
        | top =>
          exact iff_of_true (WithTop.coe_lt_top _) ⟨WithTop.coe_lt_top _,WithTop.top_ne_coe⟩
        | coe t =>
          change ((↑(n+1:ℕ) : WithTop ℕ)<↑t) ↔
            ((↑n : WithTop ℕ)<↑t) ∧ (↑t : WithTop ℕ)≠↑(n+1:ℕ)
          constructor
          · intro h
            have ht : n+1<t := WithTop.coe_lt_coe.mp h
            exact ⟨WithTop.coe_lt_coe.mpr (by omega : n<t),
              fun he => (by omega : t≠n+1) (WithTop.coe_inj.mp he)⟩
          · rintro ⟨hl,hne⟩
            have ht : n<t := WithTop.coe_lt_coe.mp hl
            have hh : t≠n+1 := fun he => hne (congrArg (fun a : ℕ => (a : WithTop ℕ)) he)
            exact WithTop.coe_lt_coe.mpr (by omega : n+1<t)
      have pm := iid_positive_return_atom p hs x (n+1) (by omega)
      change L.measure B=_ at pm
      rw [sd,measure_sdiff ss hm.nullMeasurableSet (measure_ne_top L.measure _),ih,pm]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ,ENNReal.mul_sub (fun _ _ => ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)),mul_one]
  have series (x : E) : T x=∑' n : ℕ,(1-p x)^n := by
    let P := (canonicalSourceLawFrom K hr x).measure
    change (∫⁻ ω,optionNatToENNReal (actualFirstReturn x ω) ∂P)=_
    rw [←expectedReturnDuration_eq_lintegral_optionNatToENNReal]
    unfold expectedReturnDuration returnTimeCount
    have hm (n : ℕ) := measurableSet_before_actualFirstReturn x n
    rw [lintegral_tsum (fun n => (Measurable.ite (hm n) measurable_const measurable_const).aemeasurable)]
    apply tsum_congr
    intro n
    rw [←surv x n]
    have he : (fun ω : ℕ → E => if beforeReturnTime (actualFirstReturn x) n ω then (1:ℝ≥0∞) else 0) =
        {ω | beforeReturnTime (actualFirstReturn x) n ω}.indicator (fun _ => (1:ℝ≥0∞)) := by
      funext ω
      simp [Set.indicator]
    rw [he,lintegral_indicator (hm n)]
    simp [P]
  have mean (x : E) : T x=(p x)⁻¹ := by
    rw [series,ENNReal.tsum_geometric,ENNReal.sub_sub_cancel ENNReal.one_ne_top (hs ▸ ENNReal.le_tsum x)]
  have hweights : (fun x => (T x)⁻¹)=p := funext fun x => by rw [mean,inv_inv]
  exact ⟨surv,series,fun x => ⟨mean x,congrFun hweights x⟩,hweights ▸ iidProbabilityKernel_invariant p hs,
    by simpa only [←hweights] using hs⟩

theorem finite_irreducible_return_information [Finite E] (K : E → E → ℝ≥0∞)
    (hr : ∀ z, ∑' y,K z y=1) (hi : ∀ x y,sourceKernelLeads K x y) (x₀ : E) :
    (∀ ω : ℕ → E, ∃ y,pathVisitCount y ω=⊤) ∧
    (∀ μ : Measure E,(∀ x, μ {x}≠⊤) → μ univ<⊤) ∧
    (∀ x,chapterPositiveRecurrent K hr x) ∧
    (∃! π : Measure E, IsProbabilityMeasure π ∧ chapterInvariantMeasure K π) ∧
    ∀ π : Measure E, IsProbabilityMeasure π → chapterInvariantMeasure K π →
      ∀ x, π {x}=(canonicalMeanReturnTime K hr x)⁻¹ ∧ canonicalMeanReturnTime K hr x=(π {x})⁻¹ := by
  classical
  letI := Fintype.ofFinite E
  have hc := finite_irreducible_positiveRecurrent K hr hi x₀
  refine ⟨?_,?_,?_⟩
  · intro ω
    by_contra! h
    have ht := finite_path_total_visits_eq_top ω
    rw [tsum_fintype] at ht
    exact (ENNReal.sum_lt_top.mpr (fun y _ => lt_top_iff_ne_top.mpr (h y))).ne ht
  · intro μ hf
    have eqμ := congrArg (fun η : Measure E => η univ) (Measure.sum_smul_dirac μ)
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype] at eqμ
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at eqμ
    exact eqμ ▸ ENNReal.sum_lt_top.mpr fun y _ => lt_top_iff_ne_top.mpr (hf y)
  · rcases (positive_null_invariant_measure_dichotomy K hr hi hc.1 x₀).2 with h|h
    · refine ⟨h.1,h.2.2.1,fun π hπ hμ x => ?_⟩
      have he := h.2.2.2 π hπ hμ x
      exact ⟨he,by rw [he,inv_inv]⟩
    · exact ((hc.2.1 x₀).ne (h.1 x₀).2).elim

end ProSto.Markov
