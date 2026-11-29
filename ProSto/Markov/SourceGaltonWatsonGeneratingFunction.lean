import ProSto.Markov.SourceGaltonWatsonMarkov
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The generating function `g(s)=E(s^X)=∑ p_z s^z` of the Galton–Watson
reproduction law `P` (`ch-markov.tex`, "Fonction génératrice" and "Probabilité
d'extinction"): values, monotonicity, continuity, left derivative `g'(1^-)=m`,
(strict) convexity, and the fixed points of `g` on `[0,1]` in the three
regimes `m ≤ 1`, `m > 1`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set ProSto.Conditioning
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

/-- Source generating function `g(s) = E(s^X) = ∫ s^y dP(y)` of the reproduction law. -/
def gwPGF (μ : Measure ℕ) (s : ℝ) : ℝ := ∫ y, s ^ y ∂μ

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

theorem gw_pow_integrable {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun y : ℕ => s ^ y) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 y)]
      exact pow_le_one₀ hs.1 hs.2)

/-- `g(s) = ∑_{z ≥ 0} p_z s^z`, `p_z = P({z})`. -/
theorem gwPGF_eq_series {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    gwPGF μ s = ∑' z : ℕ, μ.real {z} * s ^ z := by
  rw [gwPGF, integral_countable (gw_pow_integrable μ hs)]
  simp [smul_eq_mul]

omit [IsProbabilityMeasure μ] in
theorem gwPGF_zero : gwPGF μ 0 = μ.real {0} := by
  have h : (fun y : ℕ => (0 : ℝ) ^ y) = ({0} : Set ℕ).indicator 1 := by
    ext y; rcases y with _ | y <;> simp
  rw [gwPGF, h, integral_indicator_one (measurableSet_singleton 0)]

theorem gwPGF_one : gwPGF μ 1 = 1 := by simp [gwPGF]

theorem gwPGF_monotoneOn : MonotoneOn (gwPGF μ) (Icc 0 1) := by
  intro a ha b hb hab
  exact integral_mono (gw_pow_integrable μ ha) (gw_pow_integrable μ hb)
    (fun y => pow_le_pow_left₀ ha.1 hab y)

theorem gwPGF_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : gwPGF μ s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun y => pow_nonneg hs.1 y, ?_⟩
  have h := gwPGF_monotoneOn μ hs ⟨zero_le_one, le_rfl⟩ hs.2
  rwa [gwPGF_one] at h

theorem gwPGF_continuousOn : ContinuousOn (gwPGF μ) (Icc 0 1) := by
  refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    (fun s _ => (measurable_of_countable _).aestronglyMeasurable) ?_ (integrable_const 1)
    (ae_of_all _ fun y => (continuous_pow y).continuousOn)
  intro s hs
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 y)]
  exact pow_le_one₀ hs.1 hs.2

theorem gwPGF_iterate_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (gwPGF μ)^[n] s ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply']; exact gwPGF_mem μ ih

/-! ### Elementary inequality behind convexity and the tangent at `1` -/

theorem gw_pow_defect_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ℕ) :
    0 ≤ s ^ y - 1 - (y : ℝ) * (s - 1) := by
  have h : s ^ y - 1 - (y : ℝ) * (s - 1) =
      (1 - s) * ∑ k ∈ Finset.range y, (1 - s ^ k) := by
    rw [Finset.sum_sub_distrib, ← geom_sum_mul]; simp; ring
  rw [h]
  exact mul_nonneg (by linarith [hs.2]) (Finset.sum_nonneg fun k _ =>
    by linarith [pow_le_one₀ (n := k) hs.1 hs.2])

theorem gw_pow_defect_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {y : ℕ} (hy : 2 ≤ y) :
    0 < s ^ y - 1 - (y : ℝ) * (s - 1) := by
  have h : s ^ y - 1 - (y : ℝ) * (s - 1) =
      (1 - s) * ∑ k ∈ Finset.range y, (1 - s ^ k) := by
    rw [Finset.sum_sub_distrib, ← geom_sum_mul]; simp; ring
  rw [h]
  refine mul_pos (by linarith) (Finset.sum_pos' (fun k _ => by
    linarith [pow_le_one₀ (n := k) hs0 hs1.le]) ⟨1, Finset.mem_range.2 (by omega), ?_⟩)
  simp; linarith

/-- The mass of `{y ≥ 2}` is `1 - (p₀ + p₁)`. -/
theorem gw_tail_two_real :
    μ.real {y : ℕ | 2 ≤ y} = 1 - (μ.real {0} + μ.real {1}) := by
  have hset : {y : ℕ | 2 ≤ y} = ({0} ∪ {1})ᶜ := by
    ext y; simp; omega
  rw [hset, measureReal_compl ((measurableSet_singleton 0).union (measurableSet_singleton 1)),
    measureReal_union (by simp) (measurableSet_singleton 1)]
  simp

theorem gw_tail_two_pos (hp01 : μ.real {0} + μ.real {1} < 1) :
    μ {y : ℕ | 2 ≤ y} ≠ 0 := by
  intro h
  have h2 : μ.real {y : ℕ | 2 ≤ y} = 0 := by simp [measureReal_def, h]
  rw [gw_tail_two_real] at h2
  linarith

variable {μ}

/-- Tangent inequality at `1`: `g(s) ≥ 1 + m (s-1)` on `[0,1]`, with
`m = ∫ y dP(y)`. -/
theorem gw_defect_integral (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun y : ℕ => s ^ y - 1 - (y : ℝ) * (s - 1)) μ ∧
    ∫ y, (s ^ y - 1 - (y : ℝ) * (s - 1)) ∂μ =
      gwPGF μ s - 1 - galtonWatsonOffspringMean μ * (s - 1) := by
  have hA : Integrable (fun y : ℕ => s ^ y - 1) μ :=
    (gw_pow_integrable μ hs).sub (integrable_const 1)
  have hB : Integrable (fun y : ℕ => (y : ℝ) * (s - 1)) μ := hμ.mul_const _
  refine ⟨hA.sub hB, ?_⟩
  rw [integral_sub (f := fun y : ℕ => s ^ y - 1) (g := fun y : ℕ => (y : ℝ) * (s - 1)) hA hB,
    integral_sub (f := fun y : ℕ => s ^ y) (g := fun _ : ℕ => (1 : ℝ))
      (gw_pow_integrable μ hs) (integrable_const 1), integral_mul_const]
  simp [gwPGF, galtonWatsonOffspringMean]

/-- Tangent inequality at `1`: `g(s) ≥ 1 + m (s-1)` on `[0,1]`, with
`m = ∫ y dP(y)`. -/
theorem gwPGF_ge_tangent (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1 + galtonWatsonOffspringMean μ * (s - 1) ≤ gwPGF μ s := by
  obtain ⟨_, heq⟩ := gw_defect_integral hμ hs
  have hge := integral_nonneg (μ := μ)
    (f := fun y : ℕ => s ^ y - 1 - (y : ℝ) * (s - 1)) (fun y => gw_pow_defect_nonneg hs y)
  linarith

/-- Strict tangent inequality on `[0,1)` when `P({y ≥ 2}) > 0`. -/
theorem gwPGF_gt_tangent (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (htail : μ {y : ℕ | 2 ≤ y} ≠ 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 + galtonWatsonOffspringMean μ * (s - 1) < gwPGF μ s := by
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs1.le⟩
  obtain ⟨hint, heq⟩ := gw_defect_integral hμ hs
  have hpos : 0 < ∫ y, (s ^ y - 1 - (y : ℝ) * (s - 1)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y => gw_pow_defect_nonneg hs y) hint]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 htail) (measure_mono fun y hy => ?_)
    exact (gw_pow_defect_pos hs0 hs1 hy).ne'
  linarith

/-! ### Left derivative at `1` -/

/-- Source claim `g'(1^-) = m`: the left derivative of `g` at `1` is the mean. -/
theorem gwPGF_hasDerivWithinAt_one (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) :
    HasDerivWithinAt (gwPGF μ) (galtonWatsonOffspringMean μ) (Iic 1) 1 := by
  rw [← hasDerivWithinAt_inter (t := Ioi (0 : ℝ)) (Ioi_mem_nhds zero_lt_one),
    hasDerivWithinAt_iff_tendsto_slope]
  set l := 𝓝[(Iic (1 : ℝ) ∩ Ioi 0) \ {1}] (1 : ℝ)
  let G : ℝ → ℝ := fun t => ∫ y, ∑ k ∈ Finset.range y, t ^ k ∂μ
  have hmem : ∀ᶠ t in l, t ∈ (Iic (1 : ℝ) ∩ Ioi 0) \ {1} := self_mem_nhdsWithin
  have heq : ∀ᶠ t in l, G t = slope (gwPGF μ) 1 t := by
    filter_upwards [hmem] with t ht
    obtain ⟨⟨ht1, ht0⟩, htne⟩ := ht
    have htne' : t - 1 ≠ 0 := sub_ne_zero.2 htne
    have hs : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, ht1⟩
    show ∫ y, ∑ k ∈ Finset.range y, t ^ k ∂μ = _
    rw [slope_def_field, gwPGF_one, gwPGF]
    have hgeom : ∀ y : ℕ, t ^ y - 1 = (∑ k ∈ Finset.range y, t ^ k) * (t - 1) :=
      fun y => (geom_sum_mul t y).symm
    have hint : Integrable (fun y : ℕ => ∑ k ∈ Finset.range y, t ^ k) μ := by
      have : (fun y : ℕ => ∑ k ∈ Finset.range y, t ^ k) =
          fun y => (t - 1)⁻¹ * (t ^ y - 1) := by
        funext y; rw [hgeom y]; field_simp
      rw [this]
      exact ((gw_pow_integrable μ hs).sub (integrable_const 1)).const_mul _
    have h1 : (∫ y, t ^ y ∂μ) - 1 = ∫ y, (t ^ y - 1) ∂μ := by
      rw [integral_sub (gw_pow_integrable μ hs) (integrable_const 1)]; simp
    rw [h1]
    simp_rw [hgeom]
    rw [integral_mul_const]
    field_simp
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun y : ℕ => (y : ℝ))
    (Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable) ?_ hμ
    (ae_of_all _ fun y => ?_)
  · filter_upwards [hmem] with t ht
    obtain ⟨⟨ht1, ht0⟩, _⟩ := ht
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg ht0.le k)]
    calc ∑ k ∈ Finset.range y, t ^ k ≤ ∑ _k ∈ Finset.range y, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => pow_le_one₀ ht0.le ht1
      _ = y := by simp
  · have hc : Continuous fun t : ℝ => ∑ k ∈ Finset.range y, t ^ k := by fun_prop
    have h := hc.tendsto 1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h

/-! ### Convexity -/

theorem gwPGF_convexOn : ConvexOn ℝ (Icc 0 1) (gwPGF μ) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul, gwPGF]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((gw_pow_integrable μ hx).const_mul a) ((gw_pow_integrable μ hy).const_mul b)]
  refine integral_mono (gw_pow_integrable μ hxy)
    (((gw_pow_integrable μ hx).const_mul a).add ((gw_pow_integrable μ hy).const_mul b))
    (fun k => ?_)
  have := (convexOn_pow k).2 (show x ∈ Ici (0 : ℝ) from hx.1) (show y ∈ Ici (0 : ℝ) from hy.1)
    ha hb hab
  simpa [smul_eq_mul] using this

/-- Strict convexity when `p₀ + p₁ < 1`. -/
theorem gwPGF_strictConvexOn (hp01 : μ.real {0} + μ.real {1} < 1) :
    StrictConvexOn ℝ (Icc 0 1) (gwPGF μ) := by
  have htail := gw_tail_two_pos μ hp01
  refine ⟨convex_Icc 0 1, fun x hx y hy hne a b ha hb hab => ?_⟩
  have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := by
    simpa [smul_eq_mul] using convex_Icc 0 1 hx hy ha.le hb.le hab
  simp only [smul_eq_mul, gwPGF]
  have hI : Integrable (fun k : ℕ => a * x ^ k + b * y ^ k) μ :=
    ((gw_pow_integrable μ hx).const_mul a).add ((gw_pow_integrable μ hy).const_mul b)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((gw_pow_integrable μ hx).const_mul a) ((gw_pow_integrable μ hy).const_mul b),
    ← sub_pos, ← integral_sub hI (gw_pow_integrable μ hxy)]
  have hnn : ∀ k : ℕ, 0 ≤ a * x ^ k + b * y ^ k - (a * x + b * y) ^ k := fun k => by
    have := (convexOn_pow k).2 (show x ∈ Ici (0 : ℝ) from hx.1)
      (show y ∈ Ici (0 : ℝ) from hy.1) ha.le hb.le hab
    simp only [smul_eq_mul] at this; linarith
  rw [integral_pos_iff_support_of_nonneg hnn (hI.sub (gw_pow_integrable μ hxy))]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 htail) (measure_mono fun k hk => ?_)
  have := (strictConvexOn_pow hk).2 (show x ∈ Ici (0 : ℝ) from hx.1)
    (show y ∈ Ici (0 : ℝ) from hy.1) hne ha hb hab
  simp only [smul_eq_mul] at this
  simp only [Function.mem_support]; linarith

/-- When `p₀ + p₁ = 1`, `g` is affine: `g(s) = p₀ + p₁ s`. -/
theorem gwPGF_affine_of_p01 (hp01 : μ.real {0} + μ.real {1} = 1) (s : ℝ) :
    gwPGF μ s = μ.real {0} + μ.real {1} * s := by
  have h2 : μ {y : ℕ | 2 ≤ y} = 0 := by
    have h := gw_tail_two_real μ
    rw [hp01, sub_self] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have hae : ∀ᵐ y ∂μ, s ^ y =
      ({0} : Set ℕ).indicator (1 : ℕ → ℝ) y + s * ({1} : Set ℕ).indicator (1 : ℕ → ℝ) y := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) h2
    simp only [Set.mem_ofPred_eq] at hy ⊢
    by_contra h; push Not at h
    interval_cases y <;> simp at hy
  have hI0 : Integrable (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)
  have hI1 : Integrable (fun y => s * ({1} : Set ℕ).indicator (1 : ℕ → ℝ) y) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1)).const_mul s
  rw [gwPGF, integral_congr_ae hae, integral_add hI0 hI1, integral_const_mul,
    integral_indicator_one (measurableSet_singleton 0),
    integral_indicator_one (measurableSet_singleton 1)]
  ring

/-! ### Fixed points -/

/-- Subcritical/critical case: the graph of `g` lies strictly above the diagonal
on `[0,1)`, so `1` is the only fixed point in `[0,1]`. -/
theorem gwPGF_gt_self_of_mean_le_one (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hp01 : μ.real {0} + μ.real {1} < 1) (hm : galtonWatsonOffspringMean μ ≤ 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : s < gwPGF μ s := by
  have h := gwPGF_gt_tangent hμ (gw_tail_two_pos μ hp01) hs0 hs1
  nlinarith

theorem gwPGF_fixed_eq_one_of_mean_le_one (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hp01 : μ.real {0} + μ.real {1} < 1) (hm : galtonWatsonOffspringMean μ ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hfix : gwPGF μ s = s) : s = 1 := by
  by_contra hne
  have := gwPGF_gt_self_of_mean_le_one hμ hp01 hm hs.1 (lt_of_le_of_ne hs.2 hne)
  linarith

/-- Strict convexity places the graph strictly below the chord between two
fixed points `a < 1` and `1`. -/
theorem gwPGF_lt_self_between (hp01 : μ.real {0} + μ.real {1} < 1) {a s : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hfa : gwPGF μ a = a) (has : a < s) (hs1 : s < 1) :
    gwPGF μ s < s := by
  have hsc := gwPGF_strictConvexOn hp01
  set θ := (1 - s) / (1 - a)
  have h1a : 0 < 1 - a := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) h1a
  have hθ1 : 0 < 1 - θ := by
    rw [sub_pos, div_lt_one h1a]; linarith
  have hcomb : θ • a + (1 - θ) • (1 : ℝ) = s := by
    simp only [smul_eq_mul, θ]; field_simp; ring
  have := hsc.2 ha ⟨zero_le_one, le_rfl⟩ (ne_of_lt (by linarith)) hθ0 hθ1 (by ring)
  rw [hcomb, hfa, gwPGF_one] at this
  simp only [smul_eq_mul] at this hcomb
  linarith

theorem gwPGF_gt_self_below (hp01 : μ.real {0} + μ.real {1} < 1) {a s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hfa : gwPGF μ a = a) (hsa : s < a) (ha1 : a < 1) :
    s < gwPGF μ s := by
  have hsc := gwPGF_strictConvexOn hp01
  set θ := (1 - a) / (1 - s)
  have h1s : 0 < 1 - s := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) h1s
  have hθ1 : 0 < 1 - θ := by
    rw [sub_pos, div_lt_one h1s]; linarith
  have hcomb : θ • s + (1 - θ) • (1 : ℝ) = a := by
    simp only [smul_eq_mul, θ]; field_simp; ring
  have := hsc.2 hs ⟨zero_le_one, le_rfl⟩ (ne_of_lt (by linarith)) hθ0 hθ1 (by ring)
  rw [hcomb, hfa, gwPGF_one] at this
  simp only [smul_eq_mul] at this
  have hθs : θ * s + (1 - θ) = a := by simpa [smul_eq_mul] using hcomb
  nlinarith

/-- Supercritical case: there is exactly one fixed point `s_*` of `g` in `(0,1)`
(in fact in `[0,1)`); the graph of `g` is above the diagonal on `[0,s_*)` and
below it on `(s_*,1)`, so it crosses the diagonal exactly once on `(0,1)`. -/
theorem gwPGF_supercritical_fixed_point (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hp0 : 0 < μ.real {0}) (hp01 : μ.real {0} + μ.real {1} < 1)
    (hm : 1 < galtonWatsonOffspringMean μ) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, gwPGF μ s₀ = s₀ ∧
      (∀ s ∈ Ico (0 : ℝ) 1, gwPGF μ s = s → s = s₀) ∧
      (∀ s ∈ Ico (0 : ℝ) s₀, s < gwPGF μ s) ∧
      (∀ s ∈ Ioo s₀ 1, gwPGF μ s < s) := by
  -- a point `t ∈ (0,1)` with `g t < t`, from `g'(1^-) = m > 1`
  have hd := gwPGF_hasDerivWithinAt_one hμ
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hev : ∀ᶠ t in 𝓝[Iic (1 : ℝ) \ {1}] (1 : ℝ), 1 < slope (gwPGF μ) 1 t :=
    hd (Ioi_mem_nhds hm)
  have hset : Iic (1 : ℝ) \ {1} = Iio 1 := by
    ext t; simp [lt_iff_le_and_ne]
  rw [hset] at hev
  have hev2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, htI⟩ := (hev.and hev2).exists
  have hgt : gwPGF μ t < t := by
    rw [slope_def_field, gwPGF_one] at ht
    have hneg : t - 1 < 0 := by linarith [htI.2]
    rw [lt_div_iff_of_neg hneg] at ht
    linarith
  -- intermediate value theorem on `[0,t]` for `g - id`
  have hcont : ContinuousOn (fun s => gwPGF μ s - s) (Icc 0 t) :=
    ((gwPGF_continuousOn μ).mono (Icc_subset_Icc le_rfl htI.2.le)).sub continuousOn_id
  have h0 : 0 ∈ Icc ((fun s => gwPGF μ s - s) t) ((fun s => gwPGF μ s - s) 0) := by
    simp only [mem_Icc, gwPGF_zero]; constructor <;> linarith
  obtain ⟨s₀, hs₀, hfix⟩ := intermediate_value_Icc' htI.1.le hcont h0
  simp only at hfix
  have hfix' : gwPGF μ s₀ = s₀ := by linarith
  have hs₀pos : 0 < s₀ := by
    rcases eq_or_lt_of_le hs₀.1 with h | h
    · subst h; rw [gwPGF_zero] at hfix'; linarith
    · exact h
  have hs₀1 : s₀ < 1 := lt_of_le_of_lt hs₀.2 htI.2
  have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀pos.le, hs₀1.le⟩
  refine ⟨s₀, ⟨hs₀pos, hs₀1⟩, hfix', ?_, ?_, ?_⟩
  · intro s hs hfs
    rcases lt_trichotomy s s₀ with h | h | h
    · have := gwPGF_lt_self_between hp01 ⟨hs.1, hs.2.le⟩ hfs h hs₀1
      linarith
    · exact h
    · have := gwPGF_lt_self_between hp01 hs₀mem hfix' h hs.2
      linarith
  · intro s hs
    exact gwPGF_gt_self_below hp01 ⟨hs.1, by linarith [hs.2]⟩ hfix' hs.2 hs₀1
  · intro s hs
    exact gwPGF_lt_self_between hp01 hs₀mem hfix' hs.1 hs.2

/-! ### Iterates -/

theorem gwPGF_iterate_zero_monotone : Monotone fun n => (gwPGF μ)^[n] 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact (gwPGF_mem μ h0).1
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n, Function.iterate_succ_apply' _ (n + 1)]
    exact gwPGF_monotoneOn μ (gwPGF_iterate_mem μ h0 n) (gwPGF_iterate_mem μ h0 (n + 1)) ih

theorem gwPGF_iterate_le_of_le {s q : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hfix : gwPGF μ q = q) (hsq : s ≤ q) (n : ℕ) : (gwPGF μ)^[n] s ≤ q := by
  induction n with
  | zero => exact hsq
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc gwPGF μ ((gwPGF μ)^[n] s) ≤ gwPGF μ q :=
          gwPGF_monotoneOn μ (gwPGF_iterate_mem μ hs n) hq ih
      _ = q := hfix

/-- A limit of iterates `g^{∘n}(s)` is a fixed point of `g`, by continuity. -/
theorem gwPGF_iterate_limit_fixed {s L : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hL : Tendsto (fun n => (gwPGF μ)^[n] s) atTop (𝓝 L)) :
    L ∈ Icc (0 : ℝ) 1 ∧ gwPGF μ L = L := by
  have hLmem : L ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall fun n => gwPGF_iterate_mem μ hs n)
  refine ⟨hLmem, ?_⟩
  have h1 : Tendsto (fun n => gwPGF μ ((gwPGF μ)^[n] s)) atTop (𝓝 (gwPGF μ L)) :=
    ((gwPGF_continuousOn μ) L hLmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall fun n => gwPGF_iterate_mem μ hs n⟩)
  have h2 : Tendsto (fun n => gwPGF μ ((gwPGF μ)^[n] s)) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat (f := fun n => (gwPGF μ)^[n] s) 1).2 hL
    refine this.congr fun n => ?_
    simp only [Function.iterate_succ_apply']
  exact tendsto_nhds_unique h1 h2

/-- The iterates `g^{∘n}(0)` increase to the smallest fixed point of `g` in `[0,1]`. -/
theorem gwPGF_iterate_zero_tendsto_smallest_fixed :
    ∃ ρ ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (gwPGF μ)^[n] 0) atTop (𝓝 ρ) ∧
      gwPGF μ ρ = ρ ∧ ∀ q ∈ Icc (0 : ℝ) 1, gwPGF μ q = q → ρ ≤ q := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbdd : BddAbove (range fun n => (gwPGF μ)^[n] 0) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (gwPGF_iterate_mem μ h0 n).2⟩
  have hT := tendsto_atTop_ciSup gwPGF_iterate_zero_monotone hbdd
  obtain ⟨hmem, hfix⟩ := gwPGF_iterate_limit_fixed h0 hT
  refine ⟨_, hmem, hT, hfix, fun q hq hfq => ?_⟩
  exact le_of_tendsto' hT fun n => gwPGF_iterate_le_of_le h0 hq hfq hq.1 n

/-- Supercritical case: the fixed point `s_*` is attractive for every starting
point in `[0,1)`, hence `1` (where `g'(1^-) = m > 1`) is not attractive. -/
theorem gwPGF_supercritical_iterates (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hp0 : 0 < μ.real {0}) (hp01 : μ.real {0} + μ.real {1} < 1)
    (hm : 1 < galtonWatsonOffspringMean μ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hfix : gwPGF μ s₀ = s₀) :
    ∀ s ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (gwPGF μ)^[n] s) atTop (𝓝 s₀) ∧
      ¬ Tendsto (fun n => (gwPGF μ)^[n] s) atTop (𝓝 1) := by
  obtain ⟨s₁, hs₁, hfix₁, huniq, hbelow, habove⟩ :=
    gwPGF_supercritical_fixed_point hμ hp0 hp01 hm
  have hs01 : s₀ = s₁ := huniq s₀ ⟨hs₀.1.le, hs₀.2⟩ hfix
  subst hs01
  intro s hs
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hs₀I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.le, hs₀.2.le⟩
  have hbdd1 : BddAbove (range fun n => (gwPGF μ)^[n] s) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (gwPGF_iterate_mem μ hsI n).2⟩
  have hbdd0 : BddBelow (range fun n => (gwPGF μ)^[n] s) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (gwPGF_iterate_mem μ hsI n).1⟩
  -- the limit is a fixed point in `[0,1)`, hence equals `s₀`
  have hconcl : ∀ L, Tendsto (fun n => (gwPGF μ)^[n] s) atTop (𝓝 L) → L < 1 →
      Tendsto (fun n => (gwPGF μ)^[n] s) atTop (𝓝 s₀) := by
    intro L hL hL1
    obtain ⟨hLmem, hLfix⟩ := gwPGF_iterate_limit_fixed hsI hL
    rwa [← huniq L ⟨hLmem.1, hL1⟩ hLfix]
  have hconv : Tendsto (fun n => (gwPGF μ)^[n] s) atTop (𝓝 s₀) := by
    rcases le_total s s₀ with hle | hle
    · -- increasing iterates bounded by `s₀`
      have hmono : Monotone fun n => (gwPGF μ)^[n] s := by
        refine monotone_nat_of_le_succ fun n => ?_
        induction n with
        | zero =>
          rcases eq_or_lt_of_le hle with h | h
          · subst h; simp [hfix]
          · exact (hbelow s ⟨hs.1, h⟩).le
        | succ n ih =>
          rw [Function.iterate_succ_apply' _ n, Function.iterate_succ_apply' _ (n + 1)]
          exact gwPGF_monotoneOn μ (gwPGF_iterate_mem μ hsI n)
            (gwPGF_iterate_mem μ hsI (n + 1)) ih
      have hT := tendsto_atTop_ciSup hmono hbdd1
      refine hconcl _ hT (lt_of_le_of_lt ?_ hs₀.2)
      exact ciSup_le fun n => gwPGF_iterate_le_of_le hsI hs₀I hfix hle n
    · -- decreasing iterates
      have hanti : Antitone fun n => (gwPGF μ)^[n] s := by
        refine antitone_nat_of_succ_le fun n => ?_
        induction n with
        | zero =>
          rcases eq_or_lt_of_le hle with h | h
          · subst h; simp [hfix]
          · exact (habove s ⟨h, hs.2⟩).le
        | succ n ih =>
          rw [Function.iterate_succ_apply' _ n, Function.iterate_succ_apply' _ (n + 1)]
          exact gwPGF_monotoneOn μ (gwPGF_iterate_mem μ hsI (n + 1))
            (gwPGF_iterate_mem μ hsI n) ih
      have hT := tendsto_atTop_ciInf hanti hbdd0
      refine hconcl _ hT (lt_of_le_of_lt ?_ hs.2)
      exact ciInf_le hbdd0 0
  refine ⟨hconv, fun h1 => ?_⟩
  have := tendsto_nhds_unique hconv h1
  linarith [hs₀.2]

end ProSto.Markov
