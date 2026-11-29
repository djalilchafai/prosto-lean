import ProSto.Poisson.SourceExponentialWaitingTimeMemorylessness

/-! The survival equation and the two rational approximation arguments at L175–190. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- Conditioning on the original event yields the multiplicative survival function.
Continuity from below at zero extends small-time positivity to every time. -/
theorem source_memoryless_survival_steps {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (hx : ∀ᵐ ω ∂P, 0 ≤ X ω) (hn : P.map X ≠ Measure.dirac 0)
    (hres : ∀ t : ℝ, 0 ≤ t → (P[|{ω | t < X ω}]).map (fun ω => X ω - t) = P.map X) :
    let G := fun t : ℝ => P.real {ω | t < X ω}
    (∀ s t, 0 ≤ s → 0 ≤ t → G (s+t) = G s * G t) ∧
    (∀ t, 0 ≤ t → Tendsto G (𝓝[Ioi t] t) (𝓝 (G t))) ∧
    (∀ᶠ ε in 𝓝[Ioi (0:ℝ)] 0, 0 < G ε) ∧
    (∀ t ε : ℝ, 0 ≤ t → 0 < ε → ∃ n : ℕ, t ≤ (n:ℝ)*ε ∧ G ε ^ n = G (n*ε) ∧ G ε ^ n ≤ G t) ∧
    ∀ t, 0 ≤ t → 0 < G t := by
  intro G
  have hpos0 : 0 < G 0 := ENNReal.toReal_pos
    (((source_exponential_nonDirac_criteria P X hm hx).2.mp
      ((source_exponential_nonDirac_criteria P X hm hx).1.mp hn)).ne') (measure_ne_top _ _)
  have hmul (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : G (s+t) = G s * G t := by
    have h := congrArg (fun μ : Measure ℝ => μ (Ioi t)) (hres s hs)
    rw [Measure.map_apply (hm.sub_const _) measurableSet_Ioi,Measure.map_apply hm measurableSet_Ioi,
      cond_apply' (measurableSet_Ioi.preimage (hm.sub_const _))] at h
    have he : {ω | s < X ω} ∩ (fun ω => X ω-s) ⁻¹' Ioi t = {ω | s+t < X ω} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq]
      constructor <;> intros <;> (try constructor) <;> linarith
    rw [he] at h
    change _ = P {ω | t < X ω} at h
    by_cases hz : P {ω | s < X ω}=0
    · have hv := measure_mono_null (show {ω | s+t < X ω} ⊆ {ω | s < X ω} by
          intro ω hω; exact lt_of_le_of_lt (le_add_of_nonneg_right ht) hω) hz
      simp [G,Measure.real,hz,hv]
    · have eq := congrArg (fun a : ℝ≥0∞ => a * P {ω | s < X ω}) h
      rw [mul_right_comm,ENNReal.inv_mul_cancel hz (measure_ne_top _ _),one_mul] at eq
      simpa [G,Measure.real,ENNReal.toReal_mul,mul_comm] using congrArg ENNReal.toReal eq
  have hanti : Antitone G := fun _ _ hab => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun _ hω => lt_of_le_of_lt hab hω))
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hg : G = ExponentialMemorylessnessReverse.survivalReal (P.map X) := by
    funext t
    change _ = ((P.map X) (Ioi t)).toReal
    rw [Measure.map_apply hm measurableSet_Ioi]
    rfl
  have hcont (t : ℝ) (ht : 0 ≤ t) : Tendsto G (𝓝[Ioi t] t) (𝓝 (G t)) := by
    rw [hg]
    exact ExponentialMemorylessnessReverse.survivalReal_rightContinuous _ t ht
  have h0 : G 0=1 := by
    have he := hmul 0 0 le_rfl le_rfl
    simp only [zero_add] at he
    exact (mul_eq_left₀ hpos0.ne').mp he.symm
  refine ⟨hmul,hcont,(hcont 0 le_rfl).eventually (Ioi_mem_nhds hpos0),?_,
    ExponentialTailPositivity.positive_tail_of_rightContinuous_zero G hpos0 hmul
      (fun _ _ _ hab => hanti hab) (hcont 0 le_rfl)⟩
  intro t ε _ hε
  obtain ⟨n,hn'⟩ := exists_nat_gt (t/ε)
  have hn' := (div_lt_iff₀ hε).mp hn'
  have he (k : ℕ) : G (k*ε) = G ε ^ k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hmul _ _ (by positivity) hε.le,ih,pow_succ]
  exact ⟨n,hn'.le,(he n).symm,(he n).symm.le.trans (hanti hn'.le)⟩

/-- Rational bracketing gives a second extension proof using only monotonicity
and the continuity of the real power function. -/
theorem source_survival_rational_squeeze (G : ℝ → ℝ) (hbase : 0<G 1)
    (ha : AntitoneOn G (Ici 0)) (hq : ∀ q : ℚ, 0 ≤ (q : ℝ) → G q = G 1 ^ (q : ℝ))
    (t : ℝ) (ht : 0<t) :
    ∃ l u : ℕ → ℚ, StrictMono l ∧ StrictAnti u ∧
      (∀ n, 0 < (l n : ℝ) ∧ (l n : ℝ) < t ∧ t < (u n : ℝ) ∧
        G 1 ^ (u n : ℝ) ≤ G t ∧ G t ≤ G 1 ^ (l n : ℝ)) ∧
      Tendsto (fun n => (l n : ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 t) ∧ G t = G 1 ^ t := by
  obtain ⟨l,hl,hlb,hlt⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt Rat.cast_strictMono.monotone ht
  obtain ⟨u,hu,hub,hut⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  have blo n : G 1 ^ (u n : ℝ) ≤ G t := by
    rw [← hq _ (ht.trans (hub n)).le]
    exact ha ht.le (ht.trans (hub n)).le (hub n).le
  have bhi n : G t ≤ G 1 ^ (l n : ℝ) := by
    rw [← hq _ (hlb n).1.le]
    exact ha (hlb n).1.le ht.le (hlb n).2.le
  have hc := (Real.continuous_const_rpow hbase.ne').tendsto t
  refine ⟨l,u,hl,hu,fun n => ⟨(hlb n).1,(hlb n).2,hub n,blo n,bhi n⟩,hlt,hut,?_⟩
  exact le_antisymm (ge_of_tendsto' (hc.comp hlt) bhi) (le_of_tendsto' (hc.comp hut) blo)

/-- Integer and rational identities for the original tail, with both source
passages from rational times to real times. -/
theorem source_memoryless_survival_powers {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (hx : ∀ᵐ ω ∂P, 0 ≤ X ω) (hn : P.map X ≠ Measure.dirac 0)
    (hres : ∀ t : ℝ, 0 ≤ t → (P[|{ω | t < X ω}]).map (fun ω => X ω - t) = P.map X) :
    let G := fun t : ℝ => P.real {ω | t < X ω}
    (∀ n : ℕ, G n = G 1 ^ n) ∧
    (∀ a b : ℕ, 0 < b → G ((a:ℝ)/b) ^ b = G a ∧ G a = G 1 ^ a) ∧
    (∀ t : ℝ, 0 ≤ t → G t = G 1 ^ t) ∧
    ∀ t : ℝ, 0 < t → ∃ l u : ℕ → ℚ, StrictMono l ∧ StrictAnti u ∧
      (∀ n, 0 < (l n : ℝ) ∧ (l n : ℝ) < t ∧ t < (u n : ℝ) ∧
        G 1 ^ (u n : ℝ) ≤ G t ∧ G t ≤ G 1 ^ (l n : ℝ)) ∧
      Tendsto (fun n => (l n : ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 t) ∧ G t = G 1 ^ t := by
  intro G
  obtain ⟨hmul,hcont,_,_,hpos⟩ := source_memoryless_survival_steps P X hm hx hn hres
  change ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → G (s+t) = G s * G t at hmul
  change ∀ t : ℝ, 0 ≤ t → 0 < G t at hpos
  have he := hmul 0 0 le_rfl le_rfl
  simp only [zero_add] at he
  have hz : G 0 = 1 := (mul_eq_left₀ (hpos 0 le_rfl).ne').mp he.symm
  have hnat := ExponentialTailRational.tail_nat_eq_pow_one G hz hmul
  have hrat := ExponentialTailRational.tail_rational_formula G hpos hz hmul
  refine ⟨hnat,?_,ExponentialTailRational.tail_eq_rpow_one_of_rightContinuous G hpos hrat hcont,?_⟩
  · intro a b hb
    refine ⟨?_,hnat a⟩
    rw [ExponentialTailRational.tail_rational_eq_rpow_one G hpos hz hmul a b hb,
      ← Real.rpow_mul_natCast (hpos 1 (by norm_num)).le,
      div_mul_cancel₀ _ (by exact_mod_cast hb.ne'),Real.rpow_natCast,hnat a]
  · intro t ht
    apply source_survival_rational_squeeze G (hpos 1 (by norm_num)) _ hrat t ht
    exact fun _ _ _ _ hab => ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (fun _ hω => lt_of_le_of_lt hab hω))

end ProSto.Poisson
