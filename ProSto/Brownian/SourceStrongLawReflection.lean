import ProSto.Brownian.BmreflecSupremumLaw
import ProSto.Brownian.BrownianMeasureCompletion
import ProSto.Brownian.SourceFractionalIntervalRemainder
import ProSto.Brownian.SourceIntegerIncrementAverage
import Mathlib.Probability.Moments.SubGaussian

/-! The cited strong-Markov/reflection proof of the Brownian strong law,
French lines 904–906 and 1242–1284. -/
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The actual unit-block supremum in the source's elapsed-time parameter. -/
noncomputable def reflectionUnitOscillation {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  pathSupremum (B := fun u ω => |X (n+u) ω - X n ω|) 1

private theorem reflectionUnitOscillation_absoluteTime {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : reflectionUnitOscillation X n ω =
    unitIntervalIncrementSup (fun t => X t ω) n := by
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨n+u, ⟨le_add_of_nonneg_right zero_le, add_le_add_right hu.2 _⟩, rfl⟩
  · rintro ⟨s,hs,rfl⟩
    refine ⟨s-n, ⟨zero_le, (tsub_le_iff_right).mpr (by simpa [add_comm] using hs.2)⟩, ?_⟩
    dsimp only
    rw [add_tsub_cancel_of_le hs.1]

private noncomputable def compactAbsObservation (f : ℝ≥0 → ℝ) : ℝ := by
  let J := Icc (0 : ℝ≥0) 1
  let : Nonempty J := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  exact ⨆ n : ℕ, |f (denseSeq J n)|

private theorem measurable_compactAbsObservation : Measurable compactAbsObservation := by
  apply Measurable.iSup
  intro n
  exact (measurable_pi_apply _).abs

private theorem compactAbsObservation_on_path {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    compactAbsObservation f = sSup ((fun t => |f t|) '' Icc (0 : ℝ≥0) 1) := by
  let J := Icc (0 : ℝ≥0) 1
  let : Nonempty J := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let g := fun t : J => |f t|
  change (⨆ n, g (denseSeq J n)) = _
  have hcg : Continuous g := hf.abs.comp continuous_subtype_val
  rw [← iSup_range', (denseRange_denseSeq J).ciSup' hcg,
    ← sSup_range]
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.1,t.2,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

/-- Stationarity of the actual block suprema on the original probability
space, without requiring the raw path supremum to be product-measurable. -/
theorem reflection_unit_oscillation_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) (n : ℕ) :
    IdentDistrib (reflectionUnitOscillation X n)
      (pathSupremum (B := fun t ω => |X t ω|) 1) P P := by
  let D := fun t ω => X ((n : ℝ≥0)+t) ω - X n ω
  have hD := hX.shift (n : ℝ≥0)
  have hdm (t : ℝ≥0) : Measurable (D t) := (hm _).sub (hm _)
  have hp : IdentDistrib (fun ω t => D t ω) (fun ω t => X t ω) P P :=
    ⟨(measurable_pi_iff.mpr hdm).aemeasurable, (measurable_pi_iff.mpr hm).aemeasurable,
      brownian_pathMap_law_eq hD hX hdm hm⟩
  have hd := hp.comp measurable_compactAbsObservation
  refine (IdentDistrib.of_ae_eq hd.aemeasurable_fst ?_).symm.trans
    (hd.trans (IdentDistrib.of_ae_eq hd.aemeasurable_snd ?_))
  · filter_upwards [hD.cont] with ω hc
    exact compactAbsObservation_on_path hc
  · filter_upwards [hX.cont] with ω hc
    exact compactAbsObservation_on_path hc

/-- The initial block equals the unshifted supremum almost surely. The block law
is stationary and the entire process law is invariant under negation. -/
theorem reflection_unit_oscillation_initial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) (n : ℕ) :
    reflectionUnitOscillation X 0 =ᵐ[P] pathSupremum (B := fun t ω => |X t ω|) 1 ∧
    IdentDistrib (reflectionUnitOscillation X n) (reflectionUnitOscillation X 0) P P ∧
    P.map (fun ω t => X t ω) = P.map (fun ω t => -X t ω) := by
  refine ⟨?_, (reflection_unit_oscillation_stationary hX hm n).trans
    (reflection_unit_oscillation_stationary hX hm 0).symm,
    brownian_pathMap_law_eq hX hX.neg hm (fun t => (hm t).neg)⟩
  filter_upwards [hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
  simp [reflectionUnitOscillation, pathSupremum, hω]

private theorem doubled_supremum_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (x : ℝ) (hx : 0 ≤ x) :
    P {ω | x ≤ pathSupremum (B := X) 1 ω} = 2 * P {ω | x ≤ X 1 ω} := by
  let : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  have hsup : P {ω | x ≤ pathSupremum (B := X) 1 ω} = P {ω | x ≤ |X 1 ω|} :=
    bmreflec_supremum_abs_tails P.completion X (brownian_completion_isBrownian P hX)
      (brownian_completion_eval_measurable P X hm) 1 zero_lt_one x hx
  let L := {ω | X 1 ω ≤ -x}
  let R := {ω | x < X 1 ω}
  have hnot : ∀ᵐ ω ∂P, X 1 ω ≠ x := by
    apply ae_iff.mpr
    simpa using brownian_positive_time_no_atom hX 1 zero_lt_one x
  have hr : R =ᵐ[P] {ω | x ≤ X 1 ω} := hnot.mono fun ω hh =>
    propext (lt_iff_le_and_ne.trans (and_iff_left hh.symm))
  have he : {ω | x ≤ |X 1 ω|} =ᵐ[P] L ∪ R := by
    filter_upwards [hnot] with ω hw
    change (x ≤ |X 1 ω|) = (X 1 ω ≤ -x ∨ x < X 1 ω)
    rw [le_abs]
    apply propext
    constructor
    · rintro (h|h)
      · right; exact lt_of_le_of_ne h hw.symm
      · left; linarith
    · rintro (h|h)
      · right; linarith
      · exact Or.inl h.le
  have hd : Disjoint L R := disjoint_left.mpr fun ω h1 h2 =>
    (not_lt_of_ge (show X 1 ω ≤ x from h1.trans (neg_le_self hx))) h2
  rw [hsup, measure_congr he, measure_union hd (measurableSet_lt measurable_const (hm 1)),
    measure_congr hr, two_mul]
  exact congrArg (fun p => p + P {ω | x ≤ X 1 ω}) (brownian_eval_symmetric_tails hX hm 1 x)

/-- The two reflection tails and the full union-bound chain for |B|. -/
theorem reflection_unit_oscillation_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    let M := reflectionUnitOscillation X
    let S := P {ω | x ≤ pathSupremum (B := X) 1 ω}
    let I := P {ω | pathInfimum (B := X) 1 ω ≤ -x}
    let q := P {ω | x ≤ X 1 ω}
    P {ω | x ≤ M n ω} = P {ω | x ≤ M 0 ω} ∧
    P {ω | x ≤ M 0 ω} ≤ S+I ∧ I=S ∧ S=2*q ∧
    P {ω | x ≤ M n ω} ≤ 4*q := by
  let U := pathSupremum (B := fun t ω => |X t ω|) 1
  have hl (k : ℕ) : P {ω | x ≤ reflectionUnitOscillation X k ω} = P {ω | x ≤ U ω} :=
    (reflection_unit_oscillation_stationary hX hm k).measure_mem_eq (s := Ici x) measurableSet_Ici
  have hS := doubled_supremum_tail hX hm x hx
  have hI : P {ω | pathInfimum (B := X) 1 ω ≤ -x} = 2 * P {ω | x ≤ X 1 ω} := by
    have hneg := doubled_supremum_tail hX.neg (fun t => (hm t).neg) x hx
    have h1 : {ω | x ≤ pathSupremum (B := fun t ω => -X t ω) 1 ω} =
        {ω | pathInfimum (B := X) 1 ω ≤ -x} := by
      ext ω; change (x ≤ _) ↔ (pathInfimum (B := X) 1 ω ≤ -x); rw [pathSupremum_neg_eq_neg_pathInfimum]; constructor <;> intro h <;> linarith
    have h2 : {ω | x ≤ -X 1 ω} = {ω | X 1 ω ≤ -x} := by
      ext ω; change (x ≤ -X 1 ω) ↔ (X 1 ω ≤ -x); constructor <;> intro h <;> linarith
    change P {ω | x ≤ pathSupremum (B := fun t ω => -X t ω) 1 ω} = 2 * P {ω | x ≤ -X 1 ω} at hneg
    rw [h1, h2, brownian_eval_symmetric_tails hX hm 1 x] at hneg
    exact hneg
  have hu : P {ω | x ≤ U ω} ≤
      P {ω | x ≤ pathSupremum (B := X) 1 ω} + P {ω | pathInfimum (B := X) 1 ω ≤ -x} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hX.cont] with ω hc
    intro h
    obtain ⟨s,hs,he⟩ := isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr
      (zero_le_one : (0 : ℝ≥0) ≤ 1)) hc.abs.continuousOn
    change x ≤ sSup ((fun t => |X t ω|) '' Icc 0 1) at h
    rw [he, le_abs] at h
    rcases h with h|h
    · exact Or.inl (h.trans (le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn) ⟨s,hs,rfl⟩))
    · exact Or.inr ((csInf_le (isCompact_Icc.bddBelow_image hc.continuousOn) ⟨s,hs,rfl⟩).trans
        (by linarith))
  refine ⟨(hl n).trans (hl 0).symm, (hl 0).le.trans hu, hI.trans hS.symm, hS, ?_⟩
  rw [hl n]
  refine hu.trans ?_
  rw [hS,hI]
  ring_nf
  rfl

private theorem gaussian_endpoint_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    (x : ℝ) (hx : 0 ≤ x) : P {ω | x ≤ Z ω} ≤ ENNReal.ofReal (Real.exp (-x^2/2)) := by
  have hint := hZ.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) x)
  have h := measure_ge_le_exp_mul_mgf x hx hint
  rw [mgf_gaussianReal hZ, ← Real.exp_add] at h
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simpa only [measureReal_def, zero_mul, NNReal.coe_one, one_mul, zero_add, neg_mul, ← sq,
    show -(x^2)+x^2/2 = -x^2/2 by ring] using h

/-- Gaussian reflection tails are summable when the threshold grows as εn. -/
theorem reflection_unit_oscillation_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) :
    let M := reflectionUnitOscillation X
    (∀ n : ℕ, ∀ x ≥ 0, P {ω | x ≤ M n ω} ≤ 4 * P {ω | x ≤ X 1 ω} ∧
      4 * P {ω | x ≤ X 1 ω} ≤ ENNReal.ofReal (4*Real.exp (-x^2/2))) ∧
    ∀ ε > 0,
      (∀ n : ℕ, P {ω | ε < M n ω/(n : ℝ)} ≤
        ENNReal.ofReal (4*Real.exp (-ε^2*(n : ℝ)^2/2))) ∧
      (∑' n : ℕ, P {ω | ε < M n ω/(n : ℝ)}) < ∞ := by
  let M := reflectionUnitOscillation X
  have hZ : HasLaw (X 1) (gaussianReal 0 1) P := hX.toIsPreBrownianReal.hasLaw_eval 1
  have htail (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
      P {ω | x ≤ M n ω} ≤ 4 * P {ω | x ≤ X 1 ω} ∧
      4 * P {ω | x ≤ X 1 ω} ≤ ENNReal.ofReal (4*Real.exp (-x^2/2)) := by
    refine ⟨(reflection_unit_oscillation_tail hX hm n x hx).2.2.2.2, ?_⟩
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    simpa using mul_le_mul_right (gaussian_endpoint_tail hZ x hx) (4 : ℝ≥0∞)
  refine ⟨htail, fun ε hε => ?_⟩
  have hbound (n : ℕ) : P {ω | ε < M n ω/(n : ℝ)} ≤
      ENNReal.ofReal (4*Real.exp (-ε^2*(n : ℝ)^2/2)) := by
    by_cases h : n = 0
    · subst n
      simp [hε.not_gt]
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hh := htail n (ε*n) (by positivity)
    refine (measure_mono (show {ω | ε < M n ω/(n : ℝ)} ⊆ {ω | ε*n ≤ M n ω} from by
      intro ω hω; exact ((lt_div_iff₀ hp).mp hω).le)).trans ((hh.1.trans hh.2).trans_eq ?_)
    congr 3
    ring
  refine ⟨hbound, ?_⟩
  have he : Summable (fun n : ℕ => Real.exp (-(ε^2/2)*(n : ℝ))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 (by positivity : 0 < ε^2/2)
  have hsum : Summable (fun n : ℕ => 4*Real.exp (-ε^2*(n : ℝ)^2/2)) := by
    apply (he.mul_left 4).of_nonneg_of_le (fun _ => by positivity)
    intro n
    gcongr
    have hn : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg ε)]
  exact (ENNReal.tsum_le_tsum hbound).trans_lt hsum.tsum_ofReal_ne_top.lt_top

/-- Integer iid averages and reflection control of the unit-block maxima
give the full continuous-time strong law on the same original path. -/
theorem IsFrenchSourceBrownian.strongLaw_by_reflection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    let M := reflectionUnitOscillation X
    ∀ᵐ ω ∂P, (∀ n : ℕ, X n ω/(n : ℝ) =
        (∑ k ∈ Finset.range n, (X ((k+1 : ℕ) : ℝ≥0) ω - X k ω))/(n : ℝ)) ∧
      Tendsto (fun n : ℕ => X n ω/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => M n ω/(n : ℝ)) atTop (𝓝 0) ∧
      (∀ (n : ℕ) (t : ℝ≥0), t ∈ Icc (n : ℝ≥0) (n+1) →
        |X t ω| ≤ |X n ω| + M n ω ∧
        (0 < n → |X t ω|/(t : ℝ) ≤ |X n ω|/(n : ℝ) + M n ω/(n : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 => X t ω/(t : ℝ)) atTop (𝓝 0) := by
  let X := fun t ω => B t ω 0
  let M := reflectionUnitOscillation X
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  have htail := (reflection_unit_oscillation_subgaussian hX hm).2
  let e := fun r : ℕ => 1/((r : ℝ)+1)
  have he (r : ℕ) : 0 < e r := by dsimp [e]; positivity
  have hbc := ae_all_iff.mpr (fun r => ae_eventually_notMem (htail (e r) (he r)).2.ne)
  filter_upwards [hX.cont, hbc, (hB.integer_increment_average h0).2.2] with ω hc hh hI
  have hnorm (n : ℕ) {t : ℝ≥0} (ht : t ∈ Icc (n : ℝ≥0) (n+1)) :
      |X t ω - X n ω| ≤ M n ω := by
    rw [show M n ω = unitIntervalIncrementSup (fun t => X t ω) n from
      reflectionUnitOscillation_absoluteTime X n ω]
    exact le_csSup (isCompact_Icc.bddAbove_image (hc.sub continuous_const).abs.continuousOn)
      ⟨t,ht,rfl⟩
  have hpos (n : ℕ) : 0 ≤ M n ω := (abs_nonneg _).trans (hnorm n (t := n) ⟨le_rfl,by simp⟩)
  have hM : Tendsto (fun n : ℕ => M n ω/(n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hh r)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hpos _) (Nat.cast_nonneg _))]
    exact (le_of_not_gt (hN n hn)).trans_lt hr
  have hi : Tendsto (fun n : ℕ => X n ω/(n : ℝ)) atTop (𝓝 0) := by
    apply hI.2.1.congr'
    exact Eventually.of_forall hI.1
  refine ⟨fun n => (hI.1 n).symm,hi,hM,?_,?_⟩
  · intro n t ht
    have h := calc
      |X t ω| = |(X t ω-X n ω)+X n ω| := by rw [sub_add_cancel]
      _ ≤ |X t ω-X n ω| + |X n ω| := abs_add_le _ _
      _ ≤ M n ω + |X n ω| := add_le_add_left (hnorm n ht) _
    rw [add_comm] at h
    refine ⟨h, fun hn => ?_⟩
    rw [← add_div]
    exact (div_le_div_of_nonneg_right h t.coe_nonneg).trans
      (div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (hpos n))
        (by exact_mod_cast hn) (by exact_mod_cast ht.1))
  · have hsup : Tendsto (fun n : ℕ => unitIntervalIncrementSup (fun t => X t ω) n/(n : ℝ))
        atTop (𝓝 0) := by simpa only [M, reflectionUnitOscillation_absoluteTime] using hM
    have hr := (fractional_remainder_of_uniform_unit_bounds hc hsup).2
    have hs := hI.2.2.2.add hr
    simp only [add_zero] at hs
    apply hs.congr'
    exact Eventually.of_forall (fun t => (hI.2.2.1 t).symm)

end ProSto.Brownian
