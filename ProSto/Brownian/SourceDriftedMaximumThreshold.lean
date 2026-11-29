import ProSto.Brownian.EnglishHittingRationalExtrema
import ProSto.Brownian.LLIBrownianExponentialMaximal

/-! The strict and non-strict maxima in the exponential-martingale bound. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private theorem rationalSup_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hm : ∀ s, Measurable (X s)) (t : ℝ≥0) :
    Measurable (sourceRationalPathSup X t) := by
  have hcount : (sourceRationalInterval t).Countable :=
    ((countable_range ((↑) : ℚ → ℝ)).preimage
      (show Function.Injective ((↑) : ℝ≥0 → ℝ) from Subtype.coe_injective)).mono
      (fun _ h => by obtain ⟨q,hq⟩ := h.2; exact ⟨q,hq.symm⟩)
  let : Countable (sourceRationalInterval t) := hcount.to_subtype
  have h (ω) : sourceRationalPathSup X t ω =
      ⨆ s : sourceRationalInterval t, X s ω := by
    unfold sourceRationalPathSup iSup
    rw [Set.image_eq_range]
  simpa only [funext h] using (Measurable.iSup (fun s : sourceRationalInterval t => hm s))

/-- At positive deterministic time a Brownian coordinate cannot equal any
measurable real function of the independent subsequent increments. -/
private theorem shift_stat_ne_eval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (q : ℝ≥0) (hq : 0 < q)
    (F : (ℝ≥0 → ℝ) → ℝ) (hF : Measurable F) :
    ∀ᵐ ω ∂P, F (fun v => B (q+v) ω - B q ω) ≠ B q ω := by
  let Y := fun ω => F (fun v => B (q+v) ω - B q ω)
  have hY : Measurable Y := hF.comp (Measurable.of_eval fun v => (hm (q+v)).sub (hm q))
  have hind : IndepFun Y (B q) P :=
    (hB.toIsPreBrownianReal.indepFun_shift q).comp hF (measurable_pi_apply (⟨q,by simp⟩ : Iic q))
  have hmap := IndepFun.map_prod_eq_prod_map_map hY.aemeasurable (hm q).aemeasurable hind
  let D := {z : ℝ × ℝ | z.1 = z.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hP : P {ω | Y ω = B q ω} = 0 := by
    change P ((fun ω => (Y ω,B q ω)) ⁻¹' D) = 0
    rw [← Measure.map_apply (hY.prodMk (hm q)) hD,hmap,
      (hB.toIsPreBrownianReal.hasLaw_eval q).map_eq,Measure.prod_apply hD]
    let : NullSingletonClass (gaussianReal 0 q) := nullSingletonClass_gaussianReal hq.ne'
    have hsection (x : ℝ) : Prod.mk x ⁻¹' D = {x} := by ext y; exact eq_comm
    simp [hsection]
  rw [ae_iff]
  simpa only [not_not] using hP

/-- A Brownian maximum on a compact horizon, after subtracting any linear
drift, has no atom at a strictly positive level. This includes horizon zero. -/
theorem source_drifted_maximum_ne_level {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (α β : ℝ) (hβ : 0 < β) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, pathSupremum (B := lliBrownianDrift B α) t ω ≠ β := by
  let Y := lliBrownianDrift B α
  let q := fun n : ℕ => 1/((n : ℝ≥0) + 1)
  let F := fun (q : ℝ≥0) (f : ℝ≥0 → ℝ) =>
    β - sourceRationalPathSup (fun v (g : ℝ≥0 → ℝ) => g v - α/2 * ((q+v : ℝ≥0) : ℝ)) (t-q) f
  have hF (r) : Measurable (F r) := measurable_const.sub
    (rationalSup_measurable _ (fun v => (measurable_pi_apply v).sub measurable_const) _)
  have hall (n : ℕ) := shift_stat_ne_eval P B hB hm (q n)
    (show 0 < q n by dsimp [q]; positivity) (F (q n)) (hF _)
  filter_upwards [ae_all_iff.mpr hall,hB.cont,hB.toIsPreBrownianReal.eval_zero_ae_eq_zero]
    with ω hn hc hz
  intro hsup
  have hcY : Continuous (fun v => Y v ω) := by dsimp [Y,lliBrownianDrift]; fun_prop
  let A := (fun s => Y s ω) '' Icc (0 : ℝ≥0) t
  have hA : IsCompact A := isCompact_Icc.image hcY
  have hne : A.Nonempty := ⟨_,0,⟨le_rfl,zero_le⟩,rfl⟩
  have hmβ : β ∈ A := hsup ▸ hA.sSup_mem hne
  obtain ⟨u,hu,he⟩ := hmβ
  have hu0 : 0 < u := by
    by_contra! h
    have : u = 0 := le_antisymm h zero_le
    subst u
    simp [Y,lliBrownianDrift,hz] at he
    linarith
  obtain ⟨n,hnq⟩ := exists_nat_one_div_lt hu0
  let r := q n
  have hru : r ≤ u := hnq.le
  let G := fun v (g : ℝ≥0 → ℝ) => g v - α/2 * ((r+v : ℝ≥0) : ℝ)
  let f := fun v => B (r+v) ω - B r ω
  have hG (v) : G v f = Y (r+v) ω - B r ω := by dsimp [G,f,Y,lliBrownianDrift]; ring
  have hcG : Continuous (fun v => G v f) := by
    simp only [hG]
    exact (hcY.comp (continuous_const.add continuous_id)).sub continuous_const
  have hT : r ≤ t := hru.trans hu.2
  have hmax : pathSupremum (B := G) (t-r) f = β - B r ω := by
    apply le_antisymm
    · apply csSup_le (s := (fun v => G v f) '' Icc (0 : ℝ≥0) (t-r)) ⟨_,0,⟨le_rfl,zero_le⟩,rfl⟩
      rintro _ ⟨v,hv,rfl⟩
      change G v f ≤ _
      rw [hG]
      apply sub_le_sub_right
      change sSup A = β at hsup
      rw [← hsup]
      exact le_csSup hA.bddAbove ⟨r+v,⟨zero_le,(add_le_add_right hv.2 r).trans_eq
        (add_tsub_cancel_of_le hT)⟩,rfl⟩
    · apply le_csSup (isCompact_Icc.image hcG).bddAbove
      refine ⟨u-r,⟨zero_le,tsub_le_tsub_right hu.2 r⟩,?_⟩
      change G (u-r) f = _
      change Y u ω = β at he
      rw [hG,add_tsub_cancel_of_le hru,he]
  apply hn n
  change β - sourceRationalPathSup G (t-r) f = B r ω
  rw [sourceRationalPathSup_eq G (t-r) f hcG,hmax]
  ring

/-- Both probabilities in the source display coincide. The exponential
martingale yields the displayed bound on an arbitrary probability space. -/
theorem source_drifted_exponential_maximum_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (t : ℝ≥0) :
    let Y := lliBrownianDrift B α
    let M := fun s ω => Real.exp (α * B s ω - α^2*(s : ℝ)/2)
    Martingale M (scalarBrownianNaturalFiltration B hm) P ∧
      P {ω | β < pathSupremum (B := Y) t ω} =
        P {ω | Real.exp (α*β) ≤ pathSupremum (B := M) t ω} ∧
      P {ω | Real.exp (α*β) ≤ pathSupremum (B := M) t ω} ≤ ENNReal.ofReal (Real.exp (-α*β)) := by
  let Y := lliBrownianDrift B α
  let M := fun s ω => Real.exp (α * B s ω - α^2*(s : ℝ)/2)
  have hExp : {ω | Real.exp (α*β) ≤ pathSupremum (B := M) t ω} =ᵐ[P]
      {ω | β ≤ pathSupremum (B := Y) t ω} := by
    filter_upwards [hB.cont] with ω hc
    have hcY : Continuous (fun s => Y s ω) := by dsimp [Y,lliBrownianDrift]; fun_prop
    have hcM : Continuous (fun s => M s ω) := by dsimp [M]; fun_prop
    have hY := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).image hcY
    have hM := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).image hcM
    have hval (s) : M s ω = Real.exp (α * Y s ω) := by
      unfold M Y lliBrownianDrift
      congr 1
      ring
    apply propext
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := hM.sSup_mem ⟨_,0,⟨le_rfl,zero_le⟩,rfl⟩
      change M u ω = pathSupremum (B := M) t ω at he
      rw [← he,hval,Real.exp_le_exp,mul_le_mul_iff_right₀ hα] at h
      exact h.trans (le_csSup hY.bddAbove ⟨u,hu,rfl⟩)
    · intro h
      obtain ⟨u,hu,he⟩ := hY.sSup_mem ⟨_,0,⟨le_rfl,zero_le⟩,rfl⟩
      change Y u ω = pathSupremum (B := Y) t ω at he
      rw [← he] at h
      have hv := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hα.le)
      rw [← hval] at hv
      exact hv.trans (le_csSup hM.bddAbove ⟨u,hu,rfl⟩)
  have hStrict : {ω | β < pathSupremum (B := Y) t ω} =ᵐ[P]
      {ω | β ≤ pathSupremum (B := Y) t ω} := by
    filter_upwards [source_drifted_maximum_ne_level P B hB hm α β hβ t] with ω hn
    exact propext ⟨le_of_lt,fun h => lt_of_le_of_ne h hn.symm⟩
  refine ⟨scalarBrownian_exponential_martingale hB hm α,
    (measure_congr hStrict).trans (measure_congr hExp).symm,?_⟩
  rw [measure_congr hExp]
  exact lli_brownian_exponential_maximal P B hB hm α β hα hβ t

end ProSto.Brownian
