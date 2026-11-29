import ProSto.Poisson.GeometricMemorylessnessSource

/-! Geometric memorylessness for an actual positive-integer-valued waiting
time, with event-conditioned laws and tail probabilities on its original space. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem residual_pushforward (P : Measure Ω) (X : Ω → ℕ) (hm : Measurable X) (n : ℕ) :
    (P[|{ω | n < X ω}]).map (fun ω => X ω - n) =
      ((P.map X)[|Ioi n]).map (fun x : ℕ => x - n) := by
  ext D hD
  have hs : Measurable (fun x : ℕ => x-n) := measurable_of_countable _
  have hsr : Measurable (fun ω => X ω - n) := hs.comp hm
  rw [Measure.map_apply hsr hD,Measure.map_apply hs hD,
    ProbabilityTheory.cond_apply' (hD.preimage hsr),
    ProbabilityTheory.cond_apply' (hD.preimage hs),Measure.map_apply hm measurableSet_Ioi,
    Measure.map_apply hm (measurableSet_Ioi.inter (hD.preimage hs))]
  rfl

private theorem positive_wait_law_zero (P : Measure Ω) (X : Ω → ℕ) (hm : Measurable X)
    (hp : ∀ᵐ ω ∂P, 0 < X ω) : (P.map X) {0} = 0 := by
  rw [Measure.map_apply hm (measurableSet_singleton 0)]
  change P {ω | X ω = 0} = 0
  simpa only [not_lt,Nat.le_zero_eq] using ae_iff.mp hp

theorem source_geometric_waiting_time_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (hm : Measurable X) (hp : ∀ᵐ ω ∂P, 0 < X ω) :
    (∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ (p : ℝ) = P.real {ω | X ω=1} ∧
      P.map (fun ω => X ω-1) = geometricMeasure p) ↔
    (∀ n : ℕ, (P[|{ω | n < X ω}]).map (fun ω => X ω-n) = P.map X) := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have e := geometric_memorylessness_source_iff (P.map X) (positive_wait_law_zero P X hm hp)
  have hmap : (P.map X).map (fun x : ℕ => x-1) = P.map (fun ω => X ω-1) :=
    Measure.map_map (measurable_of_countable _) hm
  have hone : X ⁻¹' ({1} : Set ℕ) = {ω | X ω = 1} := by ext ω; rfl
  simpa only [residual_pushforward P X hm,hmap,measureReal_def,hone,
    Measure.map_apply hm (measurableSet_singleton 1)] using e

theorem source_geometric_waiting_time_tails (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (hm : Measurable X) (hp : ∀ᵐ ω ∂P, 0 < X ω)
    (hr : ∀ n : ℕ, (P[|{ω | n < X ω}]).map (fun ω => X ω-n) = P.map X) :
    let G := fun n => P.real {ω | n < X ω}
    (∀ n, 0 < G n) ∧ G 0 = 1 ∧ (∀ n m, G (n+m) = G n * G m) ∧
    (∀ n, G n = (G 1)^n) ∧ ∃ p : unitInterval, (p : ℝ) = 1-G 1 ∧
      P.map (fun ω => X ω-1) = geometricMeasure p := by
  intro G
  let μ := P.map X
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hzero := positive_wait_law_zero P X hm hp
  have hcond : ∀ n : ℕ, (μ[|Ioi n]).map (fun x : ℕ => x-n) = μ :=
    fun n => (residual_pushforward P X hm n).symm.trans (hr n)
  have hpos := geometric_memoryless_positive_tails μ hcond
  have hG (n : ℕ) : G n = (μ (Ioi n)).toReal := by rw [show μ = P.map X from rfl,Measure.map_apply hm measurableSet_Ioi]; rfl
  have pos (n) : 0 < G n := hG n ▸ ENNReal.toReal_pos (hpos n) (measure_ne_top _ _)
  have gzero : G 0=1 := by
    change (P {ω | 0 < X ω}).toReal = 1
    rw [show P {ω | 0 < X ω} = 1 from (prob_compl_eq_zero_iff (measurableSet_Ioi.preimage hm)).mp (ae_iff.mp hp),ENNReal.toReal_one]
  have mul (n m : ℕ) : G (n+m)=G n * G m := by
    have q := ConditionalLawToTail.conditional_law_identity_implies_tail_quotient μ hzero hpos hcond n m
    have q' := congrArg ENNReal.toReal q
    rw [ENNReal.toReal_div,← hG _,← hG _,← hG _] at q'
    have hh := (div_eq_iff (pos n).ne').mp q'
    simpa only [mul_comm] using hh
  obtain ⟨p,he,hgeo⟩ := GeometricMemorylessnessForward.shifted_law_is_geometric_of_memoryless μ hzero hpos hcond
  refine ⟨pos,gzero,mul,GeometricMemorylessness.tail_is_power_of_first_tail G gzero mul,p,he.trans (congrArg (1-·) (hG 1).symm),?_⟩
  exact (Measure.map_map (measurable_of_countable (fun x : ℕ => x-1)) hm).symm.trans hgeo

theorem source_geometric_conditional_tail_ratio (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (hm : Measurable X) (hp : ∀ᵐ ω ∂P, 0 < X ω) (p : unitInterval)
    (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) (hgeo : P.map (fun ω => X ω-1) = geometricMeasure p) :
    let G := fun n => P.real {ω | n < X ω}
    (∀ n : ℕ, (P[|{ω | n < X ω}]).map (fun ω => X ω-n) = P.map X) ∧
    ∀ n m : ℕ, (P[|{ω | n < X ω}]).real {ω | m < X ω-n} = G (n+m)/G n ∧
      G (n+m)/G n = (1-(p:ℝ))^m := by
  intro G
  have hp0 : p ≠ 0 := fun e => h0.ne' (congrArg Subtype.val e)
  have hp1 : p ≠ 1 := fun e => h1.ne (congrArg Subtype.val e)
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have shift : (P.map X).map (fun x : ℕ => x-1) = geometricMeasure p :=
    (Measure.map_map (measurable_of_countable _) hm).trans hgeo
  have law := GeometricMemorylessnessReverse.geometric_law_implies_memoryless
    (P.map X) (positive_wait_law_zero P X hm hp) p hp0 hp1 shift
  have hr (n : ℕ) := (residual_pushforward P X hm n).trans (law n)
  have ht := source_geometric_waiting_time_tails P X hm hp hr
  obtain ⟨r,her,hrg⟩ := ht.2.2.2.2
  have hr0 : r ≠ 0 := by
    intro e
    have eq := congrArg (fun ν : Measure ℕ => ν.real {1}) (hrg.symm.trans hgeo)
    have hleft : (geometricMeasure r).real {1} = 0 := by simp [e,geometricMeasure,measureReal_def]
    exact (geometricMeasure_real_singleton_pos hp0 hp1 1).ne' (eq.symm.trans hleft)
  have heq := congrArg (fun ν : Measure ℕ => ν.real {0}) (hrg.symm.trans hgeo)
  simp only [geometricMeasure_real_singleton hr0,geometricMeasure_real_singleton hp0,pow_zero,one_mul] at heq
  refine ⟨hr,fun n m => ?_⟩
  have hmres : Measurable (fun ω => X ω-n) := (measurable_of_countable (fun x : ℕ => x-n)).comp hm
  have hres := congrArg (fun ν : Measure ℕ => (ν (Ioi m)).toReal) (hr n)
  simp only [Measure.map_apply hmres measurableSet_Ioi,Measure.map_apply hm measurableSet_Ioi] at hres
  have mul : G (n+m) = G n * G m := ht.2.2.1 n m
  have q : G (n+m)/G n=G m := by rw [mul]; exact mul_div_cancel_left₀ _ (ht.1 n).ne'
  have hpar : G 1 = 1 - (p:ℝ) := by change (r:ℝ)=1-G 1 at her; linarith
  exact ⟨hres.trans q.symm,q.trans ((ht.2.2.2.1 m).trans (congrArg (·^m) hpar))⟩

/-- Multiplicative tails are equivalent to the conditional law when all the
conditioning events have positive mass. Positivity is derived in the forward direction. -/
theorem source_geometric_waiting_time_tail_equivalence (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (hm : Measurable X) (hp : ∀ᵐ ω ∂P, 0 < X ω) :
    let G := fun n => P.real {ω | n < X ω}
    (∀ n : ℕ, (P[|{ω | n < X ω}]).map (fun ω => X ω-n) = P.map X) ↔
      (∀ n, 0 < G n) ∧ ∀ n m, G (n+m)=G n*G m := by
  intro G
  constructor
  · intro hr
    have ht := source_geometric_waiting_time_tails P X hm hp hr
    exact ⟨ht.1,ht.2.2.1⟩
  · rintro ⟨hpos,hmul⟩ n
    let A := {ω | n < X ω}
    let Q := P[|A]
    let Y := fun ω => X ω - n
    have hY : Measurable Y := (measurable_of_countable (fun x : ℕ => x-n)).comp hm
    have pos : P A ≠ 0 := by
      intro h
      have ht := hpos n
      change 0 < (P A).toReal at ht
      simp [h] at ht
    let _ : IsProbabilityMeasure Q := cond_isProbabilityMeasure pos
    let _ : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    apply Measure.ext_of_Iic (Q.map Y) (P.map X)
    intro m
    have inter : A ∩ Y ⁻¹' Ioi m = {ω | n+m < X ω} := by
      ext ω
      change (n < X ω ∧ m < X ω-n) ↔ n+m < X ω
      omega
    have he : (Q.map Y) (Ioi m) = (P.map X) (Ioi m) := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [Measure.map_apply hY measurableSet_Ioi,Measure.map_apply hm measurableSet_Ioi]
      change (P[(Y ⁻¹' Ioi m) | A]).toReal = G m
      rw [cond_apply' (measurableSet_Ioi.preimage hY),inter,ENNReal.toReal_mul,ENNReal.toReal_inv]
      change (G n)⁻¹ * G (n+m) = G m
      rw [hmul n m,← mul_assoc,inv_mul_cancel₀ (hpos n).ne',one_mul]
    rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),he,measure_univ,measure_univ]

end ProSto.Poisson
