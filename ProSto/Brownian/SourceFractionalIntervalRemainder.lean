import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import ProSto.Brownian.MBSLLNDyadicRationalPathwiseLimit
import ProSto.Brownian.BmpropFullSourceTheorem

/-! Uniform control of the fractional-time increment and failure of the
Poisson endpoint squeeze in the French Brownian strong-law discussion. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ProSto.Brownian

/-- Largest absolute displacement from the left endpoint on the nth unit interval. -/
noncomputable def unitIntervalIncrementSup (f : ℝ≥0 → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun s => |f s - f n|) '' Icc (n : ℝ≥0) (n + 1))

private theorem unitIntervalIncrementSup_bound {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (n : ℕ) {s : ℝ≥0} (hs : s ∈ Icc (n : ℝ≥0) (n + 1)) :
    |f s - f n| ≤ unitIntervalIncrementSup f n :=
  le_csSup (isCompact_Icc.bddAbove_image ((hf.sub continuous_const).abs.continuousOn))
    ⟨s, hs, rfl⟩

private theorem unitIntervalIncrementSup_nonneg {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (n : ℕ) : 0 ≤ unitIntervalIncrementSup f n :=
  (abs_nonneg _).trans (unitIntervalIncrementSup_bound hf n (s := n) ⟨le_rfl, by simp⟩)

/-- The uniform unit-interval estimate suffices for all real times. -/
theorem fractional_remainder_of_uniform_unit_bounds {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (h : Tendsto (fun n : ℕ => unitIntervalIncrementSup f n / (n : ℝ)) atTop (𝓝 0)) :
    let N := fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊
    (∀ t : ℝ≥0, 1 ≤ t → |(f t - f (N t)) / (t : ℝ)| ≤
      unitIntervalIncrementSup f (N t) / (N t : ℝ)) ∧
    Tendsto (fun t : ℝ≥0 => (f t - f (N t)) / (t : ℝ)) atTop (𝓝 0) := by
  let N := fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊
  have hb (t : ℝ≥0) (ht : 1 ≤ t) : |(f t - f (N t)) / (t : ℝ)| ≤
      unitIntervalIncrementSup f (N t) / (N t : ℝ) := by
    have hlo : (N t : ℝ) ≤ t := Nat.floor_le t.coe_nonneg
    have hhi : (t : ℝ) < N t + 1 := Nat.lt_floor_add_one _
    have hp : 0 < (N t : ℝ) := by
      have h1 : 1 ≤ N t := (Nat.le_floor_iff t.coe_nonneg).mpr (by exact_mod_cast ht)
      exact_mod_cast (by omega : 0 < N t)
    have hs : t ∈ Icc (N t : ℝ≥0) (N t + 1) :=
      ⟨by exact_mod_cast hlo, by exact_mod_cast hhi.le⟩
    rw [abs_div, abs_of_nonneg t.coe_nonneg]
    exact (div_le_div_of_nonneg_right (unitIntervalIncrementSup_bound hf _ hs) t.coe_nonneg).trans
      (div_le_div_of_nonneg_left (unitIntervalIncrementSup_nonneg hf _) hp hlo)
  refine ⟨hb, ?_⟩
  have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlim := h.comp (tendsto_nat_floor_atTop.comp hcoe)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨r, hr⟩ := hlim ε hε
  refine ⟨max r 1, fun t ht => ?_⟩
  have hsmall := hr t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, sub_zero] at hsmall ⊢
  exact (hb t ((le_max_right _ _).trans ht)).trans_lt ((le_abs_self _).trans_lt hsmall)

private theorem unitIntervalIncrementSup_ratio_limit {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (hlim : Tendsto (fun t : ℝ≥0 => f t / (t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => unitIntervalIncrementSup f n / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨r, hr⟩ := hlim (ε/4) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_ge r
  refine ⟨max k 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right k 1).trans hn
  have hpos : (0 : ℝ) < n := by linarith
  have hrn : r ≤ (n : ℝ≥0) := hk.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have hab (s : ℝ≥0) (hs : (n : ℝ≥0) ≤ s) : |f s| ≤ (ε/4)*(s : ℝ) := by
    have hspos : (0 : ℝ) < s := hpos.trans_le (by exact_mod_cast hs)
    have hh := hr s (hrn.trans hs)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg s.coe_nonneg] at hh
    exact ((div_lt_iff₀ hspos).mp hh).le
  have hsup : unitIntervalIncrementSup f n ≤ (3*ε/4)*(n : ℝ) := by
    apply csSup_le ((nonempty_Icc.mpr (by simp)).image _)
    rintro _ ⟨s, hs, rfl⟩
    have hs' : (s : ℝ) ≤ n + 1 := by exact_mod_cast hs.2
    have htri : |f s - f n| ≤ |f s| + |f n| := by
      simpa [sub_eq_add_neg] using abs_add_le (f s) (-f n)
    have hnab := hab (n : ℝ≥0) le_rfl
    push_cast at hnab
    have hlin := (htri.trans (add_le_add (hab s hs.1) hnab)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ ε/4)) _)
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hn1)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (unitIntervalIncrementSup_nonneg hf _) hpos.le)]
  exact ((div_le_iff₀ hpos).mpr hsup).trans_lt (by linarith)

/-- On the original Brownian space the normalized unit-block suprema vanish,
and they bound the fractional remainder simultaneously at all real times. -/
theorem IsFrenchSourceBrownian.fractional_interval_remainder
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B) :
    let N := fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊
    ∀ᵐ ω ∂P, let f := fun t => B t ω 0
      Tendsto (fun n : ℕ => unitIntervalIncrementSup f n / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ t : ℝ≥0, 1 ≤ t → |(f t - f (N t)) / (t : ℝ)| ≤
        unitIntervalIncrementSup f (N t) / (N t : ℝ)) ∧
      Tendsto (fun t : ℝ≥0 => (f t - f (N t)) / (t : ℝ)) atTop (𝓝 0) := by
  have hX := hB.toIsEnglishSourceBrownian.center.zeroStart_coordinate_isBrownianReal
    (Eventually.of_forall fun ω => sub_self _) 0
  filter_upwards [hX.cont, ae_brownian_ratio_tendsto_zero_of_rational_block_bounds hX]
    with ω hc hlim
  have h := unitIntervalIncrementSup_ratio_limit hc hlim
  have hr := fractional_remainder_of_uniform_unit_bounds hc h
  simpa only [unitIntervalIncrementSup, sourceCenteredProcess, Pi.sub_apply, sub_sub_sub_cancel_right]
    using And.intro h hr

private theorem fails_squeeze_of_brownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t ∈ Ioo (n : ℝ≥0) (n + 1),
      X t ω ∉ uIcc (X n ω) (X (n + 1) ω) := by
  have hosc : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ rightOscillationEvent (B := X) n :=
    ae_all_iff.mpr fun n => bmprop_right_oscillations_natural hX hm n
  filter_upwards [hosc] with ω hω
  intro n
  let I := Icc (n : ℝ≥0) (n + 1/2)
  have hne : (I.image (fun t => X t ω)).Nonempty :=
    (nonempty_Icc.mpr (by simp)).image _
  obtain ⟨hlo,hhi⟩ := hω n (1/2) (by norm_num)
  by_contra! h
  have hall (t : ℝ≥0) (ht : t ∈ I) : X t ω ∈ uIcc (X n ω) (X (n + 1) ω) := by
    rcases ht.1.eq_or_lt with heq | hlt
    · rw [← heq]
      exact left_mem_uIcc
    · apply h t ⟨hlt, ht.2.trans_lt ?_⟩
      exact add_lt_add_right (by norm_num : (1/2 : ℝ≥0) < 1) _
  rcases le_total (X n ω) (X (n + 1) ω) with he | he
  · apply hlo.not_ge
    apply le_csInf hne
    rintro _ ⟨t, ht, rfl⟩
    have hmem := hall t ht
    rw [uIcc_of_le he] at hmem
    exact hmem.1
  · apply hhi.not_ge
    apply csSup_le hne
    rintro _ ⟨t, ht, rfl⟩
    have hmem := hall t ht
    rw [uIcc_of_ge he] at hmem
    exact hmem.2

/-- On every integer interval a Brownian path takes a value strictly outside
the interval between its two integer endpoint values, almost surely. -/
theorem IsFrenchSourceBrownian.fails_integer_endpoint_squeeze
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t ∈ Ioo (n : ℝ≥0) (n + 1),
      B t ω 0 ∉ uIcc (B n ω 0) (B (n + 1) ω 0) := by
  have hc := hB.toIsEnglishSourceBrownian.center
  have hX := hc.zeroStart_coordinate_isBrownianReal (Eventually.of_forall fun ω => sub_self _) 0
  have hm (t : ℝ≥0) : Measurable (fun ω => sourceCenteredProcess B t ω 0) :=
    (measurable_pi_apply 0).comp (hc.measurable t)
  simpa only [sourceCenteredProcess, Pi.sub_apply, mem_uIcc, sub_le_sub_iff_right] using
    fails_squeeze_of_brownianReal hX hm

end ProSto.Brownian
