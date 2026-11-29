import ProSto.Brownian.TimeInversionComplete
import ProSto.Brownian.BmpropPositiveMarginalHalf

/-! Products of bounded single-time Brownian tests need not be a single-time
test even up to almost-sure equality, for any choice of its time or Borel test. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

private theorem later_sign_not_earlier_event {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {t u : ℝ≥0} (htu : t < u) (D : Set ℝ) (hD : MeasurableSet D) :
    ¬ ∀ᵐ ω ∂P, (0 < B u ω ↔ B t ω ∈ D) := by
  intro hf
  let v := nndist (u:ℝ) (t:ℝ)
  have hv : v ≠ 0 := by
    intro hz
    have he : dist (u : ℝ) (t : ℝ) = 0 := congrArg NNReal.toReal hz
    exact htu.ne (Subtype.ext (dist_eq_zero.mp he).symm)
  have hinc := hB.toIsPreBrownianReal.hasLaw_sub u t
  have hI := hB.toIsPreBrownianReal.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := t)
    (t := u) bot_le htu.le hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hpair := (indepFun_iff_hasLaw_prodMk_prod (hB.toIsPreBrownianReal.hasLaw_eval t) hinc).mp hI
  let p := fun z : ℝ × ℝ => 0 < z.1+z.2 ↔ z.1 ∈ D
  have hm : Measurable p := (measurable_const.lt (measurable_fst.add measurable_snd)).iff
    (measurableSet_setOfPred.mp (hD.preimage measurable_fst))
  have hp : ∀ᵐ z ∂(gaussianReal 0 t).prod (gaussianReal 0 v), p z := by
    apply (hpair.ae_iff hm).mp
    filter_upwards [hf] with ω h
    simpa [p] using h
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  have hx' : ∀ᵐ y ∂(volume : Measure ℝ), 0 < x+y ↔ x ∈ D :=
    (gaussianReal_absolutelyContinuous' 0 hv).ae_le hx
  have hn := ae_iff.mp hx'
  by_cases hd : x ∈ D
  · apply (isOpen_Iio.measure_pos (volume : Measure ℝ) (nonempty_Iio (a := -x))).ne'
    apply measure_mono_null _ hn
    intro y hy h
    have hp := h.mpr hd
    change y < -x at hy
    linarith
  · apply (isOpen_Ioi.measure_pos (volume : Measure ℝ) (nonempty_Ioi (a := -x))).ne'
    apply measure_mono_null _ hn
    intro y hy h
    apply hd
    apply h.mp
    change -x < y at hy
    linarith

private theorem sign_not_distinct_time_event {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {t u : ℝ≥0} (ht : 0 < t) (hu : 0 < u) (hneq : t ≠ u) (D : Set ℝ) (hD : MeasurableSet D) :
    ¬ ∀ᵐ ω ∂P, (0 < B u ω ↔ B t ω ∈ D) := by
  rcases lt_or_gt_of_ne hneq with h | h
  · exact later_sign_not_earlier_event hB h D hD
  let D' := (fun x : ℝ => (t:ℝ)*x) ⁻¹' D
  have h' : t⁻¹ < u⁻¹ := inv_lt_inv₀ ht hu |>.2 h
  apply fun hf => later_sign_not_earlier_event (timeInverted_isBrownianReal hB) h' D'
    (hD.preimage (measurable_const.mul measurable_id)) ?_
  filter_upwards [hf] with ω he
  change (0 < (↑u⁻¹:ℝ) * B u⁻¹⁻¹ ω ↔ (t:ℝ) * ((↑t⁻¹:ℝ) * B t⁻¹⁻¹ ω) ∈ D)
  simpa only [inv_inv, NNReal.coe_inv, mul_pos_iff_of_pos_left (inv_pos.mpr (show (0:ℝ)<u from hu)),
    ← mul_assoc, mul_inv_cancel₀ (show (0:ℝ)<t from ht).ne', one_mul] using he

theorem brownian_single_time_tests_not_closed_under_products
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧
      (∀ x, |f x| ≤ 2 ∧ |g x| ≤ 4) ∧
      ∀ t : ℝ≥0, 0 < t → ∀ h : ℝ → ℝ, Measurable h →
        ¬ (fun ω => f (B 1 ω)*g (B 2 ω)) =ᵐ[P] fun ω => h (B t ω) := by
  let f := fun x : ℝ => if 0 < x then (2:ℝ) else 1
  let g := fun x : ℝ => if 0 < x then (4:ℝ) else 1
  refine ⟨f,g,Measurable.ite measurableSet_Ioi measurable_const measurable_const,
    Measurable.ite measurableSet_Ioi measurable_const measurable_const,?_,?_⟩
  · intro x
    dsimp [f,g]
    split_ifs <;> norm_num
  intro t ht h hm eq
  by_cases h2 : t = 2
  · apply sign_not_distinct_time_event hB ht (u := 1) (by norm_num) (by rw [h2]; norm_num)
      (h ⁻¹' ({2,8} : Set ℝ)) ((Set.toFinite _).measurableSet.preimage hm)
    filter_upwards [eq] with ω hω
    change (0 < B 1 ω ↔ h (B t ω) ∈ ({2,8} : Set ℝ))
    rw [← hω]
    dsimp [f,g]
    split_ifs <;> norm_num <;> linarith
  · apply sign_not_distinct_time_event hB ht (u := 2) (by norm_num) h2
      (h ⁻¹' Ioi 3) (measurableSet_Ioi.preimage hm)
    filter_upwards [eq] with ω hω
    change (0 < B 2 ω ↔ 3 < h (B t ω))
    rw [← hω]
    dsimp [f,g]
    split_ifs <;> norm_num <;> linarith

end ProSto.Brownian
