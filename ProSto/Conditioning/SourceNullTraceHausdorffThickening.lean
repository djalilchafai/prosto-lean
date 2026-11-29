import ProSto.Conditioning.SourceHausdorffTraceProbability
import ProSto.Conditioning.SourceNullEventConditioningAssembly
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.ConditionalProbability

/-! Precise constructions for the null-set trace proposal at
ch-conditionnement.tex, lines 1002–1005. In the product example the
longitudinal reference law is specified and the transverse neighborhoods
shrink to a null level. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]

/-- The normalized Hausdorff trace has the relative-mass formula and full
mass on its defining set. -/
theorem source_hausdorff_trace_on_events
    (d : ℝ) (A : Set X) (ha : MeasurableSet A) (hf : μH[d] A < ∞) (hp : 0 < μH[d] A) :
    let H := sourceHausdorffTraceProbability d A ha hf hp
    (H : Measure X) = ProbabilityTheory.cond μH[d] A ∧ (H : Measure X) A = 1 ∧
    ∀ B : Set X, (H : Measure X) B = (μH[d] A)⁻¹ * μH[d] (A ∩ B) := by
  intro H
  let M := sourceHausdorffTraceFiniteMeasure d A hf
  have hzero : M ≠ 0 := sourceHausdorffTraceFiniteMeasure_ne_zero d A ha hf hp
  have hm : (M.mass : ℝ≥0∞) = μH[d] A := by
    rw [FiniteMeasure.ennreal_mass]
    exact Measure.restrict_apply_univ A
  have h : (H : Measure X) = ProbabilityTheory.cond μH[d] A := by
    change (M.normalize : Measure X) = _
    rw [M.toMeasure_normalize_eq_of_nonzero hzero]
    ext s hs
    rw [Measure.smul_apply, ProbabilityTheory.cond, Measure.smul_apply]
    simp only [ENNReal.smul_def, smul_eq_mul]
    rw [ENNReal.coe_inv ((M.mass_nonzero_iff).mpr hzero),hm]
    rfl
  exact ⟨h, h ▸ cond_apply_self hp.ne' hf.ne, fun B => h ▸ cond_apply ha _ B⟩

/-- Isometries transport the normalized law of the set to the normalized
law of its image. -/
theorem source_hausdorff_trace_isometry
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (e : X ≃ᵢ Y) (d : ℝ) (A : Set X) (ha : MeasurableSet A)
    (hf : μH[d] A < ∞) (hp : 0 < μH[d] A) :
    let hIm := e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr ha
    let hMass := e.hausdorffMeasure_image d A
    (sourceHausdorffTraceProbability d A ha hf hp : Measure X).map e =
      (sourceHausdorffTraceProbability d (e '' A) hIm (hMass ▸ hf) (hMass ▸ hp) : Measure Y) := by
  intro hIm hMass
  ext B hB
  rw [Measure.map_apply e.continuous.measurable hB,
    (source_hausdorff_trace_on_events d A ha hf hp).2.2,
    (source_hausdorff_trace_on_events d (e '' A) hIm _ _).2.2,
    hMass, ← e.hausdorffMeasure_image d (A ∩ e ⁻¹' B), image_inter_preimage]

/-- Concentrating positive-mass events in every neighborhood of x forces
their conditional laws to converge weakly to the point mass at x. -/
theorem source_trace_shrinking_events_dirac {T : Type*} [MetricSpace T]
    [MeasurableSpace T] [BorelSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (t : T) (C : ℕ → Set T) (hc : ∀ n, MeasurableSet (C n)) (hp : ∀ n, ν (C n) ≠ 0)
    (hshrink : ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop, C n ⊆ U) :
    Tendsto (fun n => (⟨ProbabilityTheory.cond ν (C n),cond_isProbabilityMeasure (hp n)⟩ : ProbabilityMeasure T))
      atTop (@nhds (ProbabilityMeasure T) inferInstance ⟨Measure.dirac t,inferInstance⟩) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  by_cases ht : t ∈ F
  · change limsup _ _ ≤ Measure.dirac t F
    rw [show Measure.dirac t F = 1 from
      (dirac_eq_one_iff_mem hF.measurableSet).mpr ht]
    apply limsup_le_of_le (by isBoundedDefault)
    exact Eventually.of_forall fun n => by
      let _ := cond_isProbabilityMeasure (hp n)
      exact prob_le_one (μ := ProbabilityTheory.cond ν (C n))
  · have hev := hshrink Fᶜ (hF.isOpen_compl.mem_nhds ht)
    have hz : ∀ᶠ n in atTop, ProbabilityTheory.cond ν (C n) F = 0 := hev.mono fun n hn => by
      rw [cond_apply (hc n), disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr
        (fun x hx hxF => hn hx hxF)),measure_empty,mul_zero]
    change limsup (fun n => ProbabilityTheory.cond ν (C n) F) atTop ≤ _
    rw [limsup_congr hz, limsup_const]
    exact bot_le

omit [Nonempty X] in
/-- For decreasing closed thickenings of a null set, any weak probability
limit of their conditional laws is carried by the intersection. The ambient
restriction to the intersection itself is the zero measure. -/
theorem source_null_trace_weak_limit_supported
    (P : Measure X) [IsProbabilityMeasure P] (C : ℕ → Set X)
    (hc : ∀ n, IsClosed (C n)) (hdec : Antitone C) (hp : ∀ n, P (C n) ≠ 0)
    (hnull : P (⋂ n, C n) = 0) (L : ProbabilityMeasure X)
    (hlim : Tendsto (fun n => (⟨ProbabilityTheory.cond P (C n),
      cond_isProbabilityMeasure (hp n)⟩ : ProbabilityMeasure X)) atTop
        (@nhds (ProbabilityMeasure X) inferInstance L)) :
    P.restrict (⋂ n, C n) = 0 ∧ (L : Measure X) (⋂ n, C n) = 1 := by
  refine ⟨Measure.restrict_eq_zero.mpr hnull,?_⟩
  have hone (k : ℕ) : (L : Measure X) (C k) = 1 := by
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hc k)
    have he : ∀ᶠ n in atTop, ProbabilityTheory.cond P (C n) (C k) = 1 :=
      (eventually_ge_atTop k).mono fun n hn => by
        rw [cond_apply (hc n).measurableSet, inter_eq_left.mpr (hdec hn)]
        exact ENNReal.inv_mul_cancel (hp n) (measure_ne_top P _)
    change limsup (fun n => ProbabilityTheory.cond P (C n) (C k)) atTop ≤ _ at hport
    rw [limsup_congr he,limsup_const] at hport
    exact le_antisymm prob_le_one hport
  apply (mem_ae_iff_prob_eq_one (MeasurableSet.iInter fun n => (hc n).measurableSet)).mp
  have he (n : ℕ) : ∀ᵐ x ∂(L : Measure X), x ∈ C n :=
    (mem_ae_iff_prob_eq_one (hc n).measurableSet).mpr (hone n)
  exact (ae_all_iff.mpr he).mono fun _ hall => mem_iInter.mpr hall

/-- The slice embedding is an isometry. Consequently the normalized
Hausdorff trace on the slice, computed using the product metric itself,
is the pushforward of the corresponding horizontal law. -/
theorem source_hausdorff_trace_on_product_slice [SecondCountableTopology X]
    (d : ℝ) (hd : 0 ≤ d) (A : Set X) (ha : MeasurableSet A)
    (hf : μH[d] A < ∞) (hp : 0 < μH[d] A) (t : ℝ) :
    let H := sourceHausdorffTraceProbability d A ha hf hp
    μH[d] (A ×ˢ {t}) = μH[d] A ∧
    (H : Measure X).map (fun x => (x,t)) = ProbabilityTheory.cond μH[d] (A ×ˢ {t}) := by
  intro H
  let j := fun x : X => (x,t)
  have hj : Isometry j := by
    intro x y
    simp [j,Prod.edist_eq]
  have hm : μH[d] (A ×ˢ {t}) = μH[d] A := by
    rw [prod_singleton]
    exact hj.hausdorffMeasure_image (.inl hd) A
  refine ⟨hm,?_⟩
  ext B hB
  change ((H : Measure X).map j) B = _
  rw [Measure.map_apply hj.continuous.measurable hB,
    (source_hausdorff_trace_on_events d A ha hf hp).2.2,
    cond_apply (ha.prod (measurableSet_singleton t)), hm, prod_singleton,
    ← image_inter_preimage, hj.hausdorffMeasure_image (.inl hd)]

/-- In a specified independent product model, enlarging a null slice in its
transverse coordinate gives an actual weak limit. The limit is the pushforward
of the normalized Hausdorff trace by x ↦ (x,t). -/
theorem source_product_thickening_recovers_hausdorff_trace
    [SecondCountableTopology X]
    (d : ℝ) (hd : 0 ≤ d) (A : Set X) (ha : MeasurableSet A) (hf : μH[d] A < ∞) (hp : 0 < μH[d] A)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) (hnull : ν {t} = 0)
    (C : ℕ → Set ℝ) (hc : ∀ n, MeasurableSet (C n)) (hcpos : ∀ n, ν (C n) ≠ 0)
    (hinter : ⋂ n, C n = {t}) (hshrink : ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop, C n ⊆ U) :
    let H := sourceHausdorffTraceProbability d A ha hf hp
    let P := (H : Measure X).prod ν
    let T := fun n => A ×ˢ C n
    let L := H.prod (⟨Measure.dirac t,inferInstance⟩ : ProbabilityMeasure ℝ)
    P (A ×ˢ {t}) = 0 ∧ (⋂ n, T n) = A ×ˢ {t} ∧ (∀ n, P (T n) ≠ 0) ∧
    (L : Measure (X × ℝ)) = (H : Measure X).map (fun x => (x,t)) ∧
    (L : Measure (X × ℝ)) = ProbabilityTheory.cond μH[d] (A ×ˢ {t}) ∧
    ∃ Q : ℕ → ProbabilityMeasure (X × ℝ),
      (∀ n, (Q n : Measure (X × ℝ)) = ProbabilityTheory.cond P (T n)) ∧ Tendsto Q atTop (𝓝 L) := by
  intro H P T L
  have hA : (H : Measure X) A = 1 := (source_hausdorff_trace_on_events d A ha hf hp).2.1
  have hrestrict : (H : Measure X).restrict A = H :=
    Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one ha).mpr hA)
  have hm (D : Set ℝ) : P (A ×ˢ D) = ν D := by rw [Measure.prod_prod,hA,one_mul]
  let R (n : ℕ) : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.cond ν (C n),cond_isProbabilityMeasure (hcpos n)⟩
  have hr := source_trace_shrinking_events_dirac ν t C hc hcpos hshrink
  refine ⟨(hm _).trans hnull,?_,fun n => (hm _).trans_ne (hcpos n),
    Measure.prod_dirac _,(Measure.prod_dirac _).trans
      (source_hausdorff_trace_on_product_slice d hd A ha hf hp t).2,⟨fun n => H.prod (R n),?_,?_⟩⟩
  · rw [← hinter]
    ext p
    simp only [T,mem_iInter, mem_prod]
    change (∀ n, p.1 ∈ A ∧ p.2 ∈ C n) ↔ p.1 ∈ A ∧ ∀ n, p.2 ∈ C n
    exact ⟨fun h => ⟨(h 0).1,fun n => (h n).2⟩,fun ⟨h₁,h₂⟩ n => ⟨h₁,h₂ n⟩⟩
  · intro n
    change (H : Measure X).prod (ProbabilityTheory.cond ν (C n)) = ProbabilityTheory.cond P (T n)
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,hm,Measure.prod_smul_right,← Measure.prod_restrict,hrestrict]
  · exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hr)

/-- In the uniform unit square, the horizontal strips containing the null
midline have positive mass. Their conditional laws converge weakly to the
normalized one-dimensional Hausdorff measure on that line segment. -/
theorem source_square_midline_hausdorff_trace :
    let ν := sourceUnitIntervalLebesgueLaw
    let P := ν.prod ν
    let A := Icc (0 : ℝ) 1
    let S := A ×ˢ {(1/2 : ℝ)}
    let T := fun n => A ×ˢ sourceSymmetricConditioningSet n
    P S = 0 ∧ (⋂ n, T n) = S ∧ (∀ n, P (T n) ≠ 0) ∧
    ∃ (L : ProbabilityMeasure (ℝ × ℝ)) (Q : ℕ → ProbabilityMeasure (ℝ × ℝ)),
      (L : Measure (ℝ × ℝ)) = ProbabilityTheory.cond μH[1] S ∧
      (L : Measure (ℝ × ℝ)) = ν.map (fun x => (x,(1/2 : ℝ))) ∧
      (∀ n, (Q n : Measure (ℝ × ℝ)) = ProbabilityTheory.cond P (T n)) ∧
      Tendsto Q atTop (𝓝 L) := by
  intro ν P A S T
  let _ : IsProbabilityMeasure ν := sourceUnitIntervalLebesgueLaw_isProbability
  have hmass : μH[1] A = 1 := by
    rw [hausdorffMeasure_real,Real.volume_Icc]
    norm_num [A]
  have hf : μH[1] A < ∞ := hmass ▸ ENNReal.one_lt_top
  have hp : 0 < μH[1] A := hmass ▸ zero_lt_one
  let H := sourceHausdorffTraceProbability 1 A measurableSet_Icc hf hp
  have hH : (H : Measure ℝ) = ν := by
    rw [(source_hausdorff_trace_on_events 1 A measurableSet_Icc hf hp).1,
      ProbabilityTheory.cond,hmass,inv_one,one_smul,hausdorffMeasure_real]
    rfl
  have hsmall : ∀ U ∈ 𝓝 (1/2 : ℝ), ∀ᶠ n in atTop, sourceSymmetricConditioningSet n ⊆ U := by
    intro U hu
    obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp hu
    have he := (sourceConditioningSets_shrink_to_point ε hε).1
    rw [Real.ball_eq_Ioo] at hU
    exact he.mono fun _ hn => hn.trans hU
  obtain ⟨hn,hi,hp',hmap,hHaus,Q,hQ,ht⟩ := source_product_thickening_recovers_hausdorff_trace
    1 zero_le_one A measurableSet_Icc hf hp ν (1/2) sourceNullEventPoint_has_zero_mass
    sourceSymmetricConditioningSet (fun _ => measurableSet_Ioc)
    (fun n => (sourceConditioningSets_have_positive_measure n).1.ne')
    sourceConditioningSets_intersection_singleton.1 hsmall
  dsimp only [H] at hH
  exact ⟨by simpa only [hH,P,S] using hn,hi,by simpa only [hH,P,T] using hp',
    _,Q,hHaus,by simpa only [hH] using hmap,by simpa only [hH,P,T] using hQ,ht⟩

end ProSto.Conditioning
