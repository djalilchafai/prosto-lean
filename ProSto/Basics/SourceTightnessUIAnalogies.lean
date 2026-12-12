import ProSto.Basics.TightnessValleePoussin
import ProSto.Basics.UniformIntegrabilitySourceTheorem

/-!
# Tightness versus uniform integrability: the comments after theorem `tension`

Source: `ch-rappels.tex`, lines 1024–1029, right after theorem `tension`.

* Lines 1024–1025 (commented): "Lorsque `E = ℝ` et `φ` est surlinéaire, on
  reconnaît le critère d'u.i." — with `E = ℝ` and a radial superlinear
  potential `x ↦ ψ(|x|)`, the bound `sup_i ∫ φ dμ_i < ∞` of criterion (ii) of
  `tension` is exactly the de la Vallée Poussin criterion of u.i. for
  `X_i ∼ μ_i`, and it yields criterion (ii) (and (i)) of `tension`.
* Lines 1026–1027: the analogy "tension / convergence en loi" versus
  "u.i. / convergence `L¹`" is a heuristic proportion without theorem content
  (classified with no theorem credit). Vitali (on `ℝ`, with the source tail
  definition of u.i.) and Prokhorov (on `ℝ`) are given below only as
  uncredited illustrations; the endpoints for the commented lines 1024–1025
  are likewise uncredited illustrations.
* Line 1029: u.i. is a strong tightness notion tied to a moment of order `1⁺`:
  u.i. implies tightness of the laws, the converse fails (and a bounded first
  moment is not enough), any bounded moment of order `p > 1` gives u.i., and
  u.i. is equivalent to a bounded superlinear moment.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProSto.Basics

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The laws of a family of real random variables. -/
abbrev tightUiLaws (μ : Measure Ω) (X : ι → Ω → ℝ) : ι → Measure ℝ :=
  fun i => μ.map (X i)

/-- A bounded first absolute moment gives the compact-sublevel potential
`x ↦ |x|` of criterion (ii) of `tension` for the laws. -/
theorem source_compactSublevelPotential_of_bounded_first_moment
    (μ : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hbound : ∀ i, ∫⁻ ω, (‖X i ω‖₊ : ℝ≥0∞) ∂μ ≤ C) :
    HasCompactSublevelPotential (tightUiLaws μ X) := by
  refine ⟨fun x => (‖x‖₊ : ℝ≥0∞), measurable_nnNorm.coe_nnreal_ennreal, ?_, C, hC, ?_⟩
  · intro r hr
    have : {x : ℝ | (‖x‖₊ : ℝ≥0∞) ≤ r} = Metric.closedBall 0 r.toReal := by
      ext x
      simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_iff_le_toReal hr]
    rw [this]
    exact isCompact_closedBall 0 _
  · intro i
    rw [lintegral_map measurable_nnNorm.coe_nnreal_ennreal (hX i)]
    exact hbound i

/-- Source u.i. (tail form) of `(X_i)` gives a uniformly bounded first moment. -/
theorem source_bounded_first_moment_of_ui
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (h : IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, ∫⁻ ω, (‖X i ω‖₊ : ℝ≥0∞) ∂μ ≤ C := by
  obtain ⟨⟨C, hC, hb⟩, -⟩ :=
    ((uniformIntegrability_source_criteria μ X hX).1).1 h
  exact ⟨C, hC.ne, hb⟩

/-- **Line 1029, first part.** A u.i. family of real random variables has a
tight family of laws, in both forms (i) and (ii) of theorem `tension`. -/
theorem source_ui_implies_tension
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (h : IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊)) :
    IsTightFamily (tightUiLaws μ X) ∧ HasCompactSublevelPotential (tightUiLaws μ X) := by
  obtain ⟨C, hC, hb⟩ := source_bounded_first_moment_of_ui μ X hX h
  have hpot := source_compactSublevelPotential_of_bounded_first_moment μ X hX hC hb
  exact ⟨(isTightFamily_iff_hasCompactSublevelPotential _).2 hpot, hpot⟩

/-- **Lines 1024–1025 (commented).** On `E = ℝ`, the bound of criterion (ii)
of `tension` for a radial superlinear potential `x ↦ ψ(|x|)`, computed on the
laws `μ_i` of the `X_i`, is exactly the de la Vallée Poussin criterion: it is
equivalent to the source u.i. of `(X_i)`. -/
theorem source_radial_superlinear_potential_iff_ui
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    (∃ ψ : ℝ≥0 → ℝ≥0, Measurable ψ ∧ Tendsto (fun x => ψ x / x) atTop atTop ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, ∫⁻ x, (ψ ‖x‖₊ : ℝ≥0∞) ∂(tightUiLaws μ X i) ≤ C) ↔
    IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊) := by
  rw [((uniformIntegrability_source_criteria μ X hX).2.1)]
  unfold HasSourceValleePoussinPotential
  refine exists_congr fun ψ => ?_
  constructor
  · rintro ⟨hψ, hs, C, hC, hb⟩
    refine ⟨hψ, hs, C, hC, fun i => ?_⟩
    have hmap : ∫⁻ x, (ψ ‖x‖₊ : ℝ≥0∞) ∂(tightUiLaws μ X i) =
        ∫⁻ ω, (ψ ‖X i ω‖₊ : ℝ≥0∞) ∂μ :=
      lintegral_map (f := fun x : ℝ => (ψ ‖x‖₊ : ℝ≥0∞))
        (hψ.comp measurable_nnNorm).coe_nnreal_ennreal (hX i)
    exact hmap ▸ hb i
  · rintro ⟨hψ, hs, C, hC, hb⟩
    refine ⟨hψ, hs, C, hC, fun i => ?_⟩
    have hmap : ∫⁻ x, (ψ ‖x‖₊ : ℝ≥0∞) ∂(tightUiLaws μ X i) =
        ∫⁻ ω, (ψ ‖X i ω‖₊ : ℝ≥0∞) ∂μ :=
      lintegral_map (f := fun x : ℝ => (ψ ‖x‖₊ : ℝ≥0∞))
        (hψ.comp measurable_nnNorm).coe_nnreal_ennreal (hX i)
    exact hmap ▸ hb i

/-- **Lines 1024–1025 (commented), continued.** The superlinear radial
(de la Vallée Poussin) criterion on the laws implies criteria (i) and (ii) of
`tension`. -/
theorem source_radial_superlinear_potential_implies_tension
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (h : ∃ ψ : ℝ≥0 → ℝ≥0, Measurable ψ ∧ Tendsto (fun x => ψ x / x) atTop atTop ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, ∫⁻ x, (ψ ‖x‖₊ : ℝ≥0∞) ∂(tightUiLaws μ X i) ≤ C) :
    IsTightFamily (tightUiLaws μ X) ∧ HasCompactSublevelPotential (tightUiLaws μ X) :=
  source_ui_implies_tension μ X hX ((source_radial_superlinear_potential_iff_ui μ X hX).1 h)

/-- **Lines 1024–1025 (commented), non-radial form.** For an arbitrary
measurable potential `φ : ℝ → [0,∞]` that is superlinear at infinity
(quantitatively: for every `c > 0` there is `R` with `|x| ≤ c φ(x)` once
`|x| ≥ R`, i.e. `φ(x)/|x| → ∞` as `|x| → ∞`, values `∞` allowed, no symmetry),
the bound `sup_i ∫ φ dμ_i < ∞` of criterion (ii) of `tension` on the laws
implies the source u.i. of `(X_i)`. -/
theorem source_superlinear_potential_implies_ui
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ)
    (hsup : ∀ c : ℝ≥0, 0 < c → ∃ R : ℝ≥0, ∀ x : ℝ, (R : ℝ) ≤ |x| →
      ENNReal.ofReal |x| ≤ c * φ x)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ i, ∫⁻ x, φ x ∂(tightUiLaws μ X i) ≤ C) :
    IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊) := by
  intro ε hε
  let c : ℝ≥0 := ε / (C.toNNReal + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨R, hR⟩ := hsup c hc
  refine ⟨R, fun i => ?_⟩
  have hmap : ∫⁻ x, φ x ∂(tightUiLaws μ X i) = ∫⁻ ω, φ (X i ω) ∂μ :=
    lintegral_map hφ (hX i)
  calc uiTail μ (fun ω => ‖X i ω‖₊) R ≤ ∫⁻ ω, (c : ℝ≥0∞) * φ (X i ω) ∂μ := by
        unfold uiTail
        refine lintegral_mono fun ω => ?_
        by_cases h : R ≤ ‖X i ω‖₊
        · simp only [h, ite_true]
          have hR' : (R : ℝ) ≤ |X i ω| := by
            have := NNReal.coe_le_coe.2 h
            simpa [Real.norm_eq_abs] using this
          have := hR (X i ω) hR'
          rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
        · simp [h]
    _ = (c : ℝ≥0∞) * ∫⁻ ω, φ (X i ω) ∂μ := lintegral_const_mul _ (hφ.comp (hX i))
    _ ≤ (c : ℝ≥0∞) * C := by gcongr; exact hmap ▸ hb i
    _ ≤ ε := by
      rw [← ENNReal.coe_toNNReal hC, ← ENNReal.coe_mul]
      apply ENNReal.coe_le_coe.mpr
      have hpos : (0 : ℝ≥0) < C.toNNReal + 1 := by positivity
      calc c * C.toNNReal ≤ c * (C.toNNReal + 1) := by gcongr; exact le_self_add
        _ = ε := by dsimp [c]; rw [div_mul_cancel₀ _ hpos.ne']

/-- **Line 1029, "moment d'ordre `1⁺`".** A uniformly bounded moment of any
order `p > 1` gives u.i. -/
theorem source_ui_of_bounded_moment_gt_one
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C < ∞)
    (hb : ∀ i, ∫⁻ ω, ((‖X i ω‖₊ ^ p : ℝ≥0) : ℝ≥0∞) ∂μ ≤ C) :
    IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊) := by
  rw [((uniformIntegrability_source_criteria μ X hX).2.1)]
  refine ⟨fun x => x ^ p, (NNReal.continuous_rpow_const (by linarith)).measurable, ?_, C, hC, hb⟩
  have h1 : Tendsto (fun x : ℝ≥0 => x ^ (p - 1)) atTop atTop :=
    NNReal.tendsto_rpow_atTop (by linarith)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with x hx
  rw [NNReal.rpow_sub_one hx.ne']

/-- **Line 1029, "moment d'ordre `1⁺`", equivalence.** U.i. is equivalent to a
uniformly bounded superlinear moment `sup_i E ψ(|X_i|) < ∞`. -/
theorem source_ui_iff_superlinear_moment
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊) ↔
      HasSourceValleePoussinPotential μ (fun i ω => ‖X i ω‖₊) :=
  (uniformIntegrability_source_criteria μ X hX).2.1

/-! ### Strictness: tight laws, bounded first moment, but not u.i. -/

/-- The probability space `((0,1], Lebesgue)` realised on `ℝ`. -/
abbrev tightUiCounterexampleP : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure tightUiCounterexampleP :=
  ⟨by simp [tightUiCounterexampleP, Measure.restrict_apply MeasurableSet.univ]⟩

/-- `X_n = (n+1) 𝟙_{(0, 1/(n+1)]}`. -/
def tightUiCounterexampleX (n : ℕ) (ω : ℝ) : ℝ :=
  (Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹).indicator (fun _ => (n : ℝ) + 1) ω

theorem tightUiCounterexampleX_measurable (n : ℕ) : Measurable (tightUiCounterexampleX n) :=
  measurable_const.indicator measurableSet_Ioc

theorem tightUiCounterexampleX_nnnorm (n : ℕ) (ω : ℝ) :
    (‖tightUiCounterexampleX n ω‖₊ : ℝ≥0∞) =
      (Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹).indicator (fun _ => ((n : ℝ≥0∞) + 1)) ω := by
  unfold tightUiCounterexampleX
  by_cases h : ω ∈ Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹
  · rw [indicator_of_mem h, indicator_of_mem h]
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  · simp [indicator_of_notMem h]

theorem tightUiCounterexampleX_first_moment (n : ℕ) :
    ∫⁻ ω, (‖tightUiCounterexampleX n ω‖₊ : ℝ≥0∞) ∂tightUiCounterexampleP = 1 := by
  simp_rw [tightUiCounterexampleX_nnnorm]
  rw [lintegral_indicator_const measurableSet_Ioc, tightUiCounterexampleP,
    Measure.restrict_apply measurableSet_Ioc]
  have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  rw [Ioc_inter_Ioc, max_self, min_eq_left hle, Real.volume_Ioc, sub_zero]
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- **Line 1029, "fort" (strictness) and `1⁺` (order 1 is not enough).**
On a probability space, the family `X_n = (n+1) 𝟙_{(0,1/(n+1)]}` has tight laws
(criteria (i) and (ii) of `tension`) and a constant first moment `E|X_n| = 1`,
but is not uniformly integrable. -/
theorem source_tension_and_bounded_first_moment_not_ui :
    IsTightFamily (tightUiLaws tightUiCounterexampleP tightUiCounterexampleX) ∧
    HasCompactSublevelPotential (tightUiLaws tightUiCounterexampleP tightUiCounterexampleX) ∧
    (∀ n, ∫⁻ ω, (‖tightUiCounterexampleX n ω‖₊ : ℝ≥0∞) ∂tightUiCounterexampleP = 1) ∧
    ¬ IsUniformlyIntegrable tightUiCounterexampleP (fun n ω => ‖tightUiCounterexampleX n ω‖₊) := by
  have hpot := source_compactSublevelPotential_of_bounded_first_moment tightUiCounterexampleP
    tightUiCounterexampleX tightUiCounterexampleX_measurable ENNReal.one_ne_top
    (fun n => (tightUiCounterexampleX_first_moment n).le)
  refine ⟨(isTightFamily_iff_hasCompactSublevelPotential _).2 hpot, hpot,
    tightUiCounterexampleX_first_moment, ?_⟩
  intro hui
  obtain ⟨R, hR⟩ := hui (1 / 2) (by norm_num)
  let n : ℕ := ⌈(R : ℝ)⌉₊
  have htail : uiTail tightUiCounterexampleP (fun ω => ‖tightUiCounterexampleX n ω‖₊) R = 1 := by
    rw [← tightUiCounterexampleX_first_moment n]
    unfold uiTail
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹
    · have hval : ‖tightUiCounterexampleX n ω‖₊ = (n : ℝ≥0) + 1 := by
        apply NNReal.coe_injective
        simp [tightUiCounterexampleX, indicator_of_mem hω, abs_of_nonneg (by positivity : (0:ℝ) ≤ n + 1)]
      have hge : R ≤ ‖tightUiCounterexampleX n ω‖₊ := by
        rw [hval, ← NNReal.coe_le_coe]
        push_cast
        have := Nat.le_ceil (R : ℝ)
        linarith
      simp [hge]
    · have h0 : tightUiCounterexampleX n ω = 0 := by simp [tightUiCounterexampleX, indicator_of_notMem hω]
      simp [h0]
  have := hR n
  rw [htail] at this
  norm_num at this

/-! ### Lines 1026–1027: uncredited illustrations of the two sides of the analogy -/

/-- The source tail definition of u.i. for real random variables coincides with
Mathlib's `UniformIntegrable · 1`. -/
theorem source_ui_iff_uniformIntegrable_one
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊) ↔ UniformIntegrable X 1 μ := by
  have htail (i : ι) (C : ℝ≥0) :
      eLpNorm ({x | C ≤ ‖X i x‖₊}.indicator (X i)) 1 μ =
        uiTail μ (fun ω => ‖X i ω‖₊) C := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (((hX i).indicator (measurableSet_le measurable_const (hX i).nnNorm)).aestronglyMeasurable)]
    unfold uiTail
    refine lintegral_congr fun ω => ?_
    by_cases h : C ≤ ‖X i ω‖₊
    · have hm : ω ∈ {x | C ≤ ‖X i x‖₊} := h
      simp [h, eNorm_eq_nnNorm]
    · have hm : ω ∉ {x | C ≤ ‖X i x‖₊} := h
      simp [h]
  rw [uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  simp_rw [htail]
  constructor
  · intro h
    refine ⟨fun i => (hX i).aestronglyMeasurable, fun ε hε => ?_⟩
    by_cases hεt : ε = ∞
    · obtain ⟨C, hC⟩ := h 1 one_pos
      exact ⟨C, fun i => (hC i).trans (by simp [hεt])⟩
    · obtain ⟨C, hC⟩ := h ε.toNNReal (ENNReal.toNNReal_pos hε.ne' hεt)
      exact ⟨C, fun i => (hC i).trans (by rw [ENNReal.coe_toNNReal hεt])⟩
  · rintro ⟨-, h⟩ ε hε
    exact h ε (by exact_mod_cast hε)

/-- **Vitali, on the `L¹` side of the analogy (uncredited illustration of lines 1026–1027).** For
integrable real random variables on a probability space, `X_n → Y` in `L¹`
if and only if `X_n → Y` in probability and `(X_n)` is u.i. (source tail
definition). -/
theorem source_vitali_ui_L1
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hXi : ∀ n, Integrable (X n) μ) (Y : Ω → ℝ) (hY : Integrable Y μ) :
    (TendstoInMeasure μ X atTop Y ∧ IsUniformlyIntegrable μ (fun n ω => ‖X n ω‖₊)) ↔
      Tendsto (fun n => ∫⁻ ω, ‖X n ω - Y ω‖ₑ ∂μ) atTop (𝓝 0) := by
  have hL : ∀ n, MemLp (X n) 1 μ := fun n => memLp_one_iff_integrable.2 (hXi n)
  have hLY : MemLp Y 1 μ := memLp_one_iff_integrable.2 hY
  have hconv : (fun n => ∫⁻ ω, ‖X n ω - Y ω‖ₑ ∂μ) = fun n => eLpNorm (X n - Y) 1 μ := by
    funext n
    rw [eLpNorm_one_eq_lintegral_eNorm ((hL n).sub hLY).aestronglyMeasurable]
    rfl
  rw [hconv, source_ui_iff_uniformIntegrable_one μ X hX]
  have hV := tendstoInMeasure_iff_tendsto_Lp_finite (μ := μ) le_rfl ENNReal.one_ne_top hL hLY
  constructor
  · rintro ⟨hm, hui⟩
    exact hV.1 ⟨hm, hui.unifIntegrable⟩
  · intro hlim
    obtain ⟨hm, hu⟩ := hV.2 hlim
    refine ⟨hm, hu, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ENNReal.tendsto_nhds_zero.1 hlim) 1 one_pos)
    let B : ℝ≥0∞ := (∑ n ∈ Finset.range N, eLpNorm (X n - Y) 1 μ) + 1
    have hBfin : B ≠ ∞ := by
      refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.one_ne_top⟩
      exact ENNReal.sum_ne_top.2 fun n _ => ((hL n).sub hLY).eLpNorm_ne_top
    have hBle (n : ℕ) : eLpNorm (X n - Y) 1 μ ≤ B := by
      by_cases hn : n < N
      · exact (Finset.single_le_sum (f := fun n => eLpNorm (X n - Y) 1 μ)
          (fun _ _ => zero_le) (Finset.mem_range.2 hn)).trans le_self_add
      · exact (hN n (not_lt.1 hn)).trans le_add_self
    refine (iSup_le fun n => ?_ : ⨆ n, eLpNorm (X n) 1 μ ≤ B + eLpNorm Y 1 μ).trans_lt
      (ENNReal.add_lt_top.2 ⟨hBfin.lt_top, hLY.eLpNorm_lt_top⟩)
    calc eLpNorm (X n) 1 μ = eLpNorm (X n - Y + Y) 1 μ := by rw [sub_add_cancel]
      _ ≤ eLpNorm (X n - Y) 1 μ + eLpNorm Y 1 μ :=
        eLpNorm_add_le le_rfl
      _ ≤ B + eLpNorm Y 1 μ := by gcongr; exact hBle n

/-- The project's `IsTightFamily` is Mathlib's `IsTightMeasureSet` of the range. -/
theorem tightUi_isTightFamily_iff_isTightMeasureSet_range {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [BorelSpace E] [T2Space E] (ν : ι → Measure E) :
    IsTightFamily ν ↔ IsTightMeasureSet (range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    by_cases hεt : ε = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ => by simp [hεt]⟩
    obtain ⟨K, hK, hb⟩ := h ε hε.ne' hεt
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hb i
  · intro h ε hε _
    obtain ⟨K, hK, hb⟩ := h ε (pos_iff_ne_zero.2 hε)
    exact ⟨K, hK, fun i => hb _ ⟨i, rfl⟩⟩

/-- **Prokhorov, on the convergence-in-law side of the analogy (uncredited
illustration of lines 1026–1027).** For a set `S` of probability measures on `ℝ`, with the topology
of convergence in law, tightness (criterion (i) of `tension`) is equivalent to
relative compactness. -/
theorem source_prokhorov_real (S : Set (ProbabilityMeasure ℝ)) :
    IsTightFamily (fun μ : S => ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ↔
      IsCompact (closure S) := by
  have hrange : range (fun μ : S => ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) =
      {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S} := by
    ext ν
    constructor
    · rintro ⟨μ, rfl⟩
      exact ⟨μ.1, μ.2, rfl⟩
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨⟨μ, hμ⟩, rfl⟩
  rw [tightUi_isTightFamily_iff_isTightMeasureSet_range, hrange]
  exact ⟨isCompact_closure_of_isTightMeasureSet, isTightMeasureSet_of_isCompact_closure⟩

/-! ### Line 1031–1032: tightness is a condition on distribution tails -/

/-- **Lines 1031–1032.** On `ℝ`, the compact-set definition (i) of `tension`
is exactly a uniform condition on the tails of the distributions:
`sup_i μ_i({x : |x| > R}) → 0` as `R → ∞`. -/
theorem source_tension_iff_uniform_tails_real (μ : ι → Measure ℝ) :
    IsTightFamily μ ↔
      Tendsto (fun R : ℝ => ⨆ i, μ i {x | R < |x|}) atTop (𝓝 0) := by
  rw [tightUi_isTightFamily_iff_isTightMeasureSet_range, isTightMeasureSet_iff_tendsto_measure_norm_gt]
  simp only [iSup_range, Real.norm_eq_abs]

end ProSto.Basics
