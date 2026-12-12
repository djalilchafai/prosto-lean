import ProSto.Poisson.ExponentialMemorylessnessSource

/-! The exponential characterization for a random variable on its original space. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exponential_residual_pushforward (P : Measure Ω) (X : Ω → ℝ)
    (hm : Measurable X) (t : ℝ) :
    (P[|{ω | t < X ω}]).map (fun ω => X ω - t) =
      ((P.map X)[|Ioi t]).map (fun x : ℝ => x - t) := by
  ext D hD
  have hs : Measurable (fun x : ℝ => x-t) := measurable_id.sub_const t
  have hr : Measurable (fun ω => X ω - t) := hm.sub_const t
  rw [Measure.map_apply hr hD, Measure.map_apply hs hD,
    ProbabilityTheory.cond_apply' (hD.preimage hr),
    ProbabilityTheory.cond_apply' (hD.preimage hs), Measure.map_apply hm measurableSet_Ioi,
    Measure.map_apply hm (measurableSet_Ioi.inter (hD.preimage hs))]
  rfl

private theorem exponential_nonnegative_law (P : Measure Ω) (X : Ω → ℝ) (hm : Measurable X)
    (hx : ∀ᵐ ω ∂P, 0 ≤ X ω) : (P.map X) (Iio 0) = 0 := by
  rw [Measure.map_apply hm measurableSet_Iio]
  change P {ω | X ω < 0} = 0
  simpa only [not_le] using ae_iff.mp hx

theorem source_exponential_nonDirac_criteria (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hm : Measurable X) (hx : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    (P.map X ≠ Measure.dirac 0 ↔ P {ω | X ω=0} < 1) ∧
    (P {ω | X ω=0} < 1 ↔ 0 < P {ω | 0 < X ω}) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ht : P.map X ≠ Measure.dirac 0 ↔ 0 < P {ω | 0 < X ω} := by
    rw [show P {ω | 0 < X ω} = P.map X (Ioi 0) by
      rw [Measure.map_apply hm measurableSet_Ioi]; rfl]
    refine ⟨initial_tail_pos_of_nonnegative_nonDirac _ (exponential_nonnegative_law P X hm hx),?_⟩
    rintro hp hd
    simp [hd] at hp
  have hzero : P.map X ≠ Measure.dirac 0 ↔ P {ω | X ω=0} < 1 := by
    constructor
    · intro h
      apply lt_of_le_of_ne prob_le_one
      intro he
      have hz : ∀ᵐ ω ∂P, X ω = 0 :=
        (mem_ae_iff_prob_eq_one ((measurableSet_singleton (0:ℝ)).preimage hm)).mpr he
      exact h ((Measure.map_congr hz).trans (by simp))
    · intro h hd
      have eq : P {ω | X ω=0} = (P.map X) ({0} : Set ℝ) :=
        (Measure.map_apply hm (measurableSet_singleton 0)).symm
      simp [eq,hd] at h
  exact ⟨hzero,hzero.symm.trans ht⟩

theorem source_exponential_waiting_time_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hm : Measurable X) (hx : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hn : P.map X ≠ Measure.dirac 0) :
    (∃ rate : ℝ, 0 < rate ∧ P.map X = expMeasure rate) ↔
      ∀ t : ℝ, 0 ≤ t → (P[|{ω | t < X ω}]).map (fun ω => X ω-t) = P.map X := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  simpa only [exponential_residual_pushforward P X hm] using
    exponential_memorylessness_source_iff (P.map X) (exponential_nonnegative_law P X hm hx) hn

theorem source_exponential_conditional_probability (P : Measure Ω) (X : Ω → ℝ)
    (hm : Measurable X) (rate : ℝ) (hr : 0 < rate) (hl : P.map X = expMeasure rate) :
    (∀ t, 0 ≤ t → (P[|{ω | t < X ω}]).map (fun ω => X ω-t) = P.map X) ∧
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      (P[|{ω | t < X ω}]).real {ω | s < X ω-t} =
        P.real {ω | t+s < X ω}/P.real {ω | t < X ω} ∧
      P.real {ω | t+s < X ω}/P.real {ω | t < X ω} = Real.exp (-rate*s) := by
  have hcond (t : ℝ) (ht : 0 ≤ t) :
      (P[|{ω | t < X ω}]).map (fun ω => X ω-t) = P.map X := by
    rw [exponential_residual_pushforward P X hm,hl]
    exact ExponentialMeasureMemoryless.expMeasure_is_memoryless rate hr t ht
  have tail (t : ℝ) (ht : 0 ≤ t) : P.real {ω | t < X ω} = Real.exp (-rate*t) := by
    change (P (X ⁻¹' Ioi t)).toReal = _
    rw [← Measure.map_apply hm measurableSet_Ioi,hl,
      ExponentialMeasureMemoryless.expMeasure_tail_formula rate hr t ht,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ⟨hcond,fun t s ht hs => ?_⟩
  have ratio : P.real {ω | t+s < X ω}/P.real {ω | t < X ω} = Real.exp (-rate*s) := by
    rw [tail _ (add_nonneg ht hs),tail _ ht,mul_add,Real.exp_add]
    field_simp
  refine ⟨Eq.trans ?_ ratio.symm,ratio⟩
  have h := congrArg (fun μ : Measure ℝ => (μ (Ioi s)).toReal) (hcond t ht)
  simp only [Measure.map_apply (hm.sub_const t) measurableSet_Ioi,
    Measure.map_apply hm measurableSet_Ioi] at h
  exact h.trans (tail s hs)

end ProSto.Poisson
