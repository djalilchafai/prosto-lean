import ProSto.Poisson.ExponentialMemorylessnessForward

/-! The clipped-exponential law in the mathematical footnote at
ch-poisson.tex:1123–1130, including its actual density and saturation atom. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonBusBackwardLaw (rate t : ℝ) : Measure ℝ :=
  (expMeasure rate).map (fun x => min x t)

theorem poissonBus_map_min (μ : Measure ℝ) (t : ℝ) :
    μ.map (fun x => min x t)=μ.restrict (Iic t)+μ (Ioi t) • Measure.dirac t := by
  have hm : Measurable (fun x : ℝ => min x t) := measurable_id.min measurable_const
  have hl : (μ.restrict (Iic t)).map (fun x => min x t)=μ.restrict (Iic t) := by
    have he : (fun x : ℝ => min x t) =ᵐ[μ.restrict (Iic t)] id := by
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Iic] with x hx
      exact min_eq_left hx
    rw [Measure.map_congr he,Measure.map_id]
  have hr : (μ.restrict (Ioi t)).map (fun x => min x t)=μ (Ioi t) • Measure.dirac t := by
    have he : (fun x : ℝ => min x t) =ᵐ[μ.restrict (Ioi t)] (fun _ => t) := by
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with x hx
      exact min_eq_right hx.le
    rw [Measure.map_congr he,Measure.map_const,Measure.restrict_apply_univ]
  have hd : μ.restrict (Iic t)+μ.restrict (Ioi t)=μ := by
    simpa using μ.restrict_add_restrict_compl measurableSet_Iic
  calc
    μ.map (fun x => min x t) = (μ.restrict (Iic t)+μ.restrict (Ioi t)).map (fun x => min x t) := by rw [hd]
    _ = _ := by rw [Measure.map_add _ _ hm,hl,hr]

theorem poissonBus_clipped_density_atom (rate t : ℝ) (hr : 0 < rate) (ht : 0 ≤ t) :
    poissonBusBackwardLaw rate t =
      volume.withDensity ((Icc 0 t).indicator (fun x : ℝ => ENNReal.ofReal (rate*Real.exp (-rate*x))))+
        ENNReal.ofReal (Real.exp (-rate*t)) • Measure.dirac t := by
  rw [poissonBusBackwardLaw,poissonBus_map_min,ExponentialMemorylessnessForward.expMeasure_tail hr ht]
  simp only [neg_mul]
  congr 1
  change (volume.withDensity (exponentialPDF rate)).restrict (Iic t)=_
  rw [restrict_withDensity measurableSet_Iic,← withDensity_indicator measurableSet_Iic]
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · by_cases hxt : x ≤ t <;> simp [hx,hxt,exponentialPDF_of_nonneg hx,neg_mul]
  · by_cases hxt : x ≤ t <;> simp [hx,hxt,exponentialPDF_of_neg (lt_of_not_ge hx)]

theorem poissonBus_backward_law_probability (rate t : ℝ) (hr : 0 < rate) :
    IsProbabilityMeasure (poissonBusBackwardLaw rate t) := by
  let := isProbabilityMeasure_expMeasure hr
  unfold poissonBusBackwardLaw
  infer_instance

theorem poissonBus_backward_law_Ici (rate t u : ℝ) :
    poissonBusBackwardLaw rate t (Ici u) =
      if u ≤ t then expMeasure rate (Ici u) else 0 := by
  have hm : Measurable (fun x : ℝ => min x t) := measurable_id.min measurable_const
  rw [poissonBusBackwardLaw,Measure.map_apply hm measurableSet_Ici]
  by_cases hu : u ≤ t
  · have he : (fun x : ℝ => min x t) ⁻¹' Ici u=Ici u := by
      ext x
      simp [le_min_iff,hu]
    rw [he,ite_eq_left hu]
  · have he : (fun x : ℝ => min x t) ⁻¹' Ici u=∅ := by
      ext x
      simp [le_min_iff,hu]
    rw [he,ite_eq_right hu,measure_empty]

theorem poissonBus_exp_singleton (rate u : ℝ) : expMeasure rate {u}=0 := by
  change volume.withDensity (exponentialPDF rate) {u}=0
  rw [withDensity_apply _ (measurableSet_singleton u)]
  simp

theorem poissonBus_exp_Ici (rate u : ℝ) (hr : 0 < rate) :
    expMeasure rate (Ici u)=
      if 0 ≤ u then ENNReal.ofReal (Real.exp (-rate*u)) else 1 := by
  let := isProbabilityMeasure_expMeasure hr
  by_cases hu : 0 ≤ u
  · have he : Ici u=Ioi u ∪ {u} := by
      ext x
      simp only [mem_Ici,mem_union,mem_Ioi,mem_singleton_iff]
      constructor
      · intro h
        by_cases hlt : u < x
        · exact Or.inl hlt
        · exact Or.inr (by linarith)
      · rintro (h|h) <;> linarith
    rw [ite_eq_left hu,he,measure_union (disjoint_left.mpr (by
      intro x hx hxu
      have heq : x=u := mem_singleton_iff.mp hxu
      have hlt : u < x := hx
      linarith))
      (measurableSet_singleton u),poissonBus_exp_singleton,add_zero,
      ExponentialMemorylessnessForward.expMeasure_tail hr hu]
    simp only [neg_mul]
  · rw [ite_eq_right hu]
    apply le_antisymm prob_le_one
    have hz : expMeasure rate (Ioi 0)=1 := by
      simpa using ExponentialMemorylessnessForward.expMeasure_tail hr (le_refl (0:ℝ))
    calc
      1 = expMeasure rate (Ioi 0) := hz.symm
      _ ≤ expMeasure rate (Ici u) := measure_mono (by intro x hx; exact (le_of_not_ge hu).trans hx.le)

end ProSto.Poisson
