import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact

/-!
# Minimal measurable mean-value selector

The source's footnote chooses the smallest intermediate point satisfying the
mean-value equality. We encode intermediate points as
`min x b + t * |x-b|` for `t ∈ [0,1]`, define the least solution parameter,
and prove its Borel measurability by testing minima of the absolute residual
on compact intervals `[0,q]` with rational `q`.

The measurable-selection statements assume the continuity of `deriv f`, which
follows from the source's `C¹` hypothesis; the pointwise MVT existence lemma
itself only needs differentiability.
-/

namespace ProSto.Basics

noncomputable def meanValueResidual (f : ℝ → ℝ) (x b t : ℝ) : ℝ :=
  f x - f b - deriv f (min x b + t * |x - b|) * (x - b)

/-- The equation in the source has at least one solution in the compact unit interval. -/
theorem meanValueRoot_nonempty (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (x b : ℝ) : ∃ t ∈ Set.Icc (0 : ℝ) 1, meanValueResidual f x b t = 0 := by
  by_cases h : x = b
  · subst b
    refine ⟨0, by norm_num, ?_⟩
    simp [meanValueResidual]
  · have hab : min x b < max x b := by
      rcases lt_or_gt_of_ne h with hx | hx
      · exact (min_lt_iff.mpr (Or.inl hx)).trans_le (le_max_right ..)
      · exact (min_lt_iff.mpr (Or.inr hx)).trans_le (le_max_left ..)
    obtain ⟨y, hy, hderiv⟩ := exists_deriv_eq_slope f hab
      (hf.continuous.continuousOn)
      (hf.differentiableOn)
    have hspan : 0 < |x - b| := abs_pos.mpr (sub_ne_zero.mpr h)
    let t := (y - min x b) / |x - b|
    have hwidth : max x b - min x b = |x - b| := by
      rcases le_total x b with hxb | hbx
      · simp [min_eq_left hxb, max_eq_right hxb, abs_of_nonpos (sub_nonpos.mpr hxb)]
      · simp [min_eq_right hbx, max_eq_left hbx, abs_of_nonneg (sub_nonneg.mpr hbx)]
    refine ⟨t, ?_, ?_⟩
    · constructor
      · dsimp [t]
        apply div_nonneg (sub_nonneg.mpr (le_of_lt hy.1)) (le_of_lt hspan)
      · dsimp [t]
        rw [← hwidth]
        apply (div_le_one (sub_pos.mpr hab)).2
        linarith [hy.2]
    · have ht : min x b + t * |x - b| = y := by
        dsimp [t]
        field_simp
        ring
      rw [meanValueResidual, ht, hderiv]
      have hslope : (f (max x b) - f (min x b)) /
          (max x b - min x b) * (x - b) = f x - f b := by
        rcases le_total x b with hxb | hbx
        · simp [min_eq_left hxb, max_eq_right hxb]
          field_simp
          ring
        · simp [min_eq_right hbx, max_eq_left hbx]
          field_simp
      linarith

/-- The compact parameter interval used by the source's minimal choice. -/
def unitMeanValueRoots (f : ℝ → ℝ) (x b : ℝ) : Set ℝ :=
  {t | t ∈ Set.Icc 0 1 ∧ meanValueResidual f x b t = 0}

/-- When the derivative is continuous, the source's equality set is compact. -/
theorem isCompact_unitMeanValueRoots (f : ℝ → ℝ) (x b : ℝ)
    (hderiv : Continuous (deriv f)) : IsCompact (unitMeanValueRoots f x b) := by
  change IsCompact (Set.Icc (0 : ℝ) 1 ∩ {t | meanValueResidual f x b t = 0})
  apply isCompact_Icc.inter_right
  exact IsClosed.preimage (by
      have hy : Continuous fun t : ℝ => min x b + t * |x - b| := by fun_prop
      have hg : Continuous fun t : ℝ => deriv f (min x b + t * |x - b|) := hderiv.comp hy
      have hc : Continuous fun t : ℝ => f x - f b - deriv f (min x b + t * |x - b|) * (x - b) := by
        exact continuous_const.sub (hg.mul continuous_const)
      exact hc) isClosed_singleton

/-- The least parameter realizing the source's mean-value equality. -/
noncomputable def minimalMeanValueParameter (f : ℝ → ℝ) (x b : ℝ) : ℝ :=
  sInf (unitMeanValueRoots f x b)

/-- The minimal parameter is a root and is below every other unit-interval root. -/
theorem minimalMeanValueParameter_spec (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hderiv : Continuous (deriv f)) (x b : ℝ) :
    minimalMeanValueParameter f x b ∈ unitMeanValueRoots f x b ∧
      ∀ t ∈ unitMeanValueRoots f x b,
        minimalMeanValueParameter f x b ≤ t := by
  have hne : (unitMeanValueRoots f x b).Nonempty := by
    obtain ⟨t, ht, heq⟩ := meanValueRoot_nonempty f hf x b
    exact ⟨t, ht, heq⟩
  exact (isCompact_unitMeanValueRoots f x b hderiv).isLeast_sInf hne

/-- Joint continuity of the residual for a continuously differentiable function. -/
theorem continuous_meanValueResidual_joint (f : ℝ → ℝ)
    (hf : Continuous f) (hderiv : Continuous (deriv f)) :
    Continuous (fun z : (ℝ × ℝ) × ℝ =>
      meanValueResidual f z.1.1 z.1.2 z.2) := by
  let X : (ℝ × ℝ) × ℝ → ℝ := fun z => z.1.1
  let B : (ℝ × ℝ) × ℝ → ℝ := fun z => z.1.2
  let T : (ℝ × ℝ) × ℝ → ℝ := fun z => z.2
  have hX : Continuous X := continuous_fst.comp continuous_fst
  have hB : Continuous B := continuous_snd.comp continuous_fst
  have hT : Continuous T := continuous_snd
  have harg : Continuous fun z : (ℝ × ℝ) × ℝ =>
      min (X z) (B z) + T z * |X z - B z| := by
    exact (hX.min hB).add (hT.mul (hX.sub hB).abs)
  have hfx : Continuous fun z : (ℝ × ℝ) × ℝ => f (X z) := hf.comp hX
  have hfb : Continuous fun z : (ℝ × ℝ) × ℝ => f (B z) := hf.comp hB
  have hdf : Continuous fun z : (ℝ × ℝ) × ℝ => deriv f (min (X z) (B z) + T z * |X z - B z|) :=
    hderiv.comp harg
  have hres : Continuous fun z : (ℝ × ℝ) × ℝ =>
      f (X z) - f (B z) - deriv f (min (X z) (B z) + T z * |X z - B z|) * (X z - B z) :=
    (hfx.sub hfb).sub (hdf.mul (hX.sub hB))
  simpa [meanValueResidual, X, B, T] using hres

/-- The minimum absolute residual on a fixed compact parameter interval is continuous
in the two endpoints. -/
noncomputable def minimumResidualAbs (f : ℝ → ℝ) (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  sInf ((fun t : ℝ => |meanValueResidual f p.1 p.2 t|) '' Set.Icc 0 q)

theorem continuous_minimumResidualAbs (f : ℝ → ℝ) (hf : Continuous f)
    (hderiv : Continuous (deriv f)) (q : ℝ) :
    Continuous (minimumResidualAbs f q) := by
  unfold minimumResidualAbs
  exact IsCompact.continuous_sInf isCompact_Icc (by
    have hj := (continuous_meanValueResidual_joint f hf hderiv).abs
    change Continuous (fun z : (ℝ × ℝ) × ℝ =>
      |meanValueResidual f z.1.1 z.1.2 z.2|)
    exact hj)

theorem minimumResidualAbs_eq_zero_iff (f : ℝ → ℝ) (x b q : ℝ) (hq : 0 ≤ q)
    (hf : Continuous f) (hderiv : Continuous (deriv f)) :
    minimumResidualAbs f q (x, b) = 0 ↔
      ∃ t ∈ Set.Icc 0 q, meanValueResidual f x b t = 0 := by
  let F : ℝ → ℝ := fun t => |meanValueResidual f x b t|
  have hF : Continuous F := by
    have h := continuous_meanValueResidual_joint f hf hderiv
    have hparam : Continuous fun t : ℝ => ((x, b), t) := continuous_const.prodMk continuous_id
    have h' := h.comp hparam
    simpa [F, meanValueResidual] using h'.abs
  have hne : (Set.Icc (0 : ℝ) q).Nonempty := ⟨0, ⟨le_rfl, hq⟩⟩
  have hmin := isCompact_Icc.exists_sInf_image_eq hne hF.continuousOn
  constructor
  · intro hz
    obtain ⟨t, ht, hval⟩ := hmin
    have hval0 : F t = 0 := by simpa [minimumResidualAbs] using hval.symm.trans hz
    exact ⟨t, ht, abs_eq_zero.mp hval0⟩
  · rintro ⟨t, ht, hroot⟩
    obtain ⟨u, hu⟩ := hne
    have hleast := (isCompact_Icc.image_of_continuousOn hF.continuousOn).isLeast_sInf
      ⟨F u, ⟨u, hu, rfl⟩⟩
    have hnonneg : 0 ≤ sInf (F '' Set.Icc 0 q) := by
      rcases hleast.1 with ⟨v, hv, hvEq⟩
      rw [← hvEq]
      exact abs_nonneg _
    have hle : sInf (F '' Set.Icc 0 q) ≤ 0 := by
      calc
        sInf (F '' Set.Icc 0 q) ≤ F t := hleast.2 ⟨t, ht, rfl⟩
        _ = 0 := by simp [F, hroot]
    simpa [minimumResidualAbs] using le_antisymm hle hnonneg

/-- Strict sublevels of the least root are exactly the rational-threshold test
from the source note. For thresholds above one, the endpoint `q = 1` is used. -/
theorem minimalMeanValueParameter_lt_iff (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hfcont : Continuous f) (hderiv : Continuous (deriv f)) (x b r : ℝ) :
    minimalMeanValueParameter f x b < r ↔
      ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (q : ℝ) < r ∧
        minimumResidualAbs f (q : ℝ) (x, b) = 0 := by
  constructor
  · intro hr
    have hs := minimalMeanValueParameter_spec f hf hderiv x b
    by_cases hr1 : 1 < r
    · refine ⟨(1 : ℚ), by norm_num, by norm_num, by exact_mod_cast hr1, ?_⟩
      have hz := (minimumResidualAbs_eq_zero_iff f x b 1 (by norm_num) hfcont hderiv).2
        ⟨minimalMeanValueParameter f x b, hs.1.1, hs.1.2⟩
      simpa using hz
    · have hrle : r ≤ 1 := le_of_not_gt hr1
      have htlo : 0 ≤ minimalMeanValueParameter f x b := hs.1.1.1
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hr
      refine ⟨q, ?_, ?_, hqhi, ?_⟩
      · exact le_trans htlo hqlo.le
      · exact hqhi.le.trans hrle
      · apply (minimumResidualAbs_eq_zero_iff f x b (q : ℝ) (le_trans htlo hqlo.le)
          hfcont hderiv).2
        exact ⟨minimalMeanValueParameter f x b, ⟨htlo, hqlo.le⟩, hs.1.2⟩
  · rintro ⟨q, hq0, hq1, hqr, hzero⟩
    obtain ⟨t, ht, hroot⟩ :=
      (minimumResidualAbs_eq_zero_iff f x b q hq0 hfcont hderiv).1 hzero
    have hs := minimalMeanValueParameter_spec f hf hderiv x b
    exact lt_of_le_of_lt
      (hs.2 t ⟨⟨ht.1, ht.2.trans hq1⟩, hroot⟩ |>.trans ht.2) hqr

/-- The prescribed least-root selection is Borel measurable in `(x,b)`. -/
theorem measurable_minimalMeanValueParameter (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hfcont : Continuous f) (hderiv : Continuous (deriv f)) :
    Measurable (fun p : ℝ × ℝ => minimalMeanValueParameter f p.1 p.2) := by
  apply measurable_of_Iio
  intro r
  change MeasurableSet {p : ℝ × ℝ | minimalMeanValueParameter f p.1 p.2 < r}
  rw [show {p : ℝ × ℝ | minimalMeanValueParameter f p.1 p.2 < r} =
      {p | ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (q : ℝ) < r ∧
        minimumResidualAbs f (q : ℝ) p = 0} by
      ext p
      exact minimalMeanValueParameter_lt_iff f hf hfcont hderiv p.1 p.2 r]
  rw [show {p : ℝ × ℝ | ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (q : ℝ) < r ∧
      minimumResidualAbs f (q : ℝ) p = 0} =
      ⋃ q : ℚ, if hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (q : ℝ) < r
        then {p : ℝ × ℝ | minimumResidualAbs f (q : ℝ) p = 0} else ∅ by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, hq0, hq1, hqr, hz⟩
        refine ⟨q, ?_⟩
        simp [hq0, hq1, hqr, hz]
      · rintro ⟨q, hq⟩
        split_ifs at hq with hc
        · exact ⟨q, hc.1, hc.2.1, hc.2.2, hq⟩
        · simp at hq]
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (q : ℝ) < r
  · simp only [dite_eq_left hq]
    exact (measurableSet_singleton (0 : ℝ)).preimage
      (continuous_minimumResidualAbs f hfcont hderiv (q : ℝ)).measurable
  · simp only [dite_eq_right hq]
    exact MeasurableSet.empty

/-- The source's selected intermediate point, reconstructed from its least
unit-interval parameter. -/
noncomputable def minimalMeanValuePoint (f : ℝ → ℝ) (x b : ℝ) : ℝ :=
  min x b + minimalMeanValueParameter f x b * |x - b|

theorem minimalMeanValuePoint_spec (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hderiv : Continuous (deriv f)) (x b : ℝ) :
    min x b ≤ minimalMeanValuePoint f x b ∧
      minimalMeanValuePoint f x b ≤ max x b ∧
      f x - f b = deriv f (minimalMeanValuePoint f x b) * (x - b) := by
  have hs := minimalMeanValueParameter_spec f hf hderiv x b
  have htlo : 0 ≤ minimalMeanValueParameter f x b := hs.1.1.1
  have hthi : minimalMeanValueParameter f x b ≤ 1 := hs.1.1.2
  have hwidth : max x b - min x b = |x - b| := by
    rcases le_total x b with hxb | hbx
    · simp [min_eq_left hxb, max_eq_right hxb, abs_of_nonpos (sub_nonpos.mpr hxb)]
    · simp [min_eq_right hbx, max_eq_left hbx, abs_of_nonneg (sub_nonneg.mpr hbx)]
  constructor
  · simp [minimalMeanValuePoint]
    positivity
  constructor
  · rw [minimalMeanValuePoint, ← hwidth]
    nlinarith [abs_nonneg (x - b)]
  · have heq := hs.1.2
    dsimp [unitMeanValueRoots] at hs
    dsimp [meanValueResidual] at heq
    simpa [minimalMeanValuePoint] using (sub_eq_iff_eq_add.mp heq)

/-- The reconstructed point is the smallest point in the unordered interval
that realizes the mean-value equality. For `x ≠ b`, every such point is
converted back to its unit-interval parameter; for `x = b` the interval is a
singleton. -/
theorem minimalMeanValuePoint_isLeast (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hderiv : Continuous (deriv f)) (x b z : ℝ)
    (hzlo : min x b ≤ z) (hzhi : z ≤ max x b)
    (heq : f x - f b = deriv f z * (x - b)) :
    minimalMeanValuePoint f x b ≤ z := by
  by_cases hxb : x = b
  · subst b
    simp [minimalMeanValuePoint] at hzlo hzhi ⊢
    linarith
  · have hspan : 0 < |x - b| := abs_pos.mpr (sub_ne_zero.mpr hxb)
    have hwidth : max x b - min x b = |x - b| := by
      rcases le_total x b with h₁ | h₁
      · simp [min_eq_left h₁, max_eq_right h₁, abs_of_nonpos (sub_nonpos.mpr h₁)]
      · simp [min_eq_right h₁, max_eq_left h₁, abs_of_nonneg (sub_nonneg.mpr h₁)]
    let t := (z - min x b) / |x - b|
    have htlo : 0 ≤ t := by
      dsimp [t]
      exact div_nonneg (sub_nonneg.mpr hzlo) hspan.le
    have hthi : t ≤ 1 := by
      dsimp [t]
      rw [← hwidth]
      apply (div_le_one (sub_pos.mpr (min_lt_max.mpr hxb))).2
      linarith
    have hzt : min x b + t * |x - b| = z := by
      dsimp [t]
      field_simp
      ring
    have hroot : meanValueResidual f x b t = 0 := by
      rw [meanValueResidual, hzt]
      linarith [heq]
    have hparam := minimalMeanValueParameter_spec f hf hderiv x b
    have hminparam : minimalMeanValueParameter f x b ≤ t :=
      hparam.2 t ⟨⟨htlo, hthi⟩, hroot⟩
    change min x b + minimalMeanValueParameter f x b * |x - b| ≤ z
    nlinarith [abs_nonneg (x - b), hzt]

theorem measurable_minimalMeanValuePoint (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hfcont : Continuous f) (hderiv : Continuous (deriv f)) :
    Measurable (fun p : ℝ × ℝ => minimalMeanValuePoint f p.1 p.2) := by
  have hm := measurable_minimalMeanValueParameter f hf hfcont hderiv
  have hx : Measurable fun p : ℝ × ℝ => p.1 := measurable_fst
  have hb : Measurable fun p : ℝ × ℝ => p.2 := measurable_snd
  have hmin : Measurable fun p : ℝ × ℝ => min p.1 p.2 := hx.min hb
  have hdiff : Measurable fun p : ℝ × ℝ => p.1 - p.2 := by fun_prop
  have habs : Measurable fun p : ℝ × ℝ => |p.1 - p.2| := by
    have h := hdiff.max hdiff.neg
    simpa [abs_eq_max_neg] using h
  change Measurable ((fun p : ℝ × ℝ => min p.1 p.2) +
    (fun p => minimalMeanValueParameter f p.1 p.2) * (fun p => |p.1 - p.2|))
  exact hmin.add (hm.mul habs)

end ProSto.Basics
