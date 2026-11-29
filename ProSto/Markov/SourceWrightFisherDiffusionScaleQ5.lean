import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Wright–Fisher mean extinction time, diffusion scale, `ch-markov.tex`
lines 4349–4360: the boundary problem `p(1-p) m_*''(p) = -2` on `(0,1)`,
`m_*(0) = m_*(1) = 0`, has the unique solution
`m_*(p) = -2 (p log p + (1-p) log (1-p))`, nonnegative on `[0,1]`; and the
numerical values `m_*(1/2) = 2 log 2 ≈ 1.39`, `d m_*(1/d) = 2 log d + O(1)`. -/

open Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Markov

/-- The source function `m_*(p) = -2 (p log p + (1-p) log (1-p))`. -/
def wrightFisherDiffusionTime (p : ℝ) : ℝ := -2 * (p * log p + (1 - p) * log (1 - p))

theorem wrightFisherDiffusionTime_continuous : Continuous wrightFisherDiffusionTime := by
  unfold wrightFisherDiffusionTime
  exact continuous_const.mul (continuous_mul_log.add
    (continuous_mul_log.comp (continuous_const.sub continuous_id)))

/-- First derivative on `(0,1)`. -/
theorem wrightFisherDiffusionTime_hasDerivAt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt wrightFisherDiffusionTime (-2 * (log p - log (1 - p))) p := by
  have hq : (1 - p) ≠ 0 := by linarith
  have e1 : HasDerivAt (fun p => p * log p) (log p + 1) p := by
    have := (hasDerivAt_id' p).mul (hasDerivAt_log h0.ne')
    exact this.congr_deriv (by field_simp)
  have e2 : HasDerivAt (fun p => (1 - p) * log (1 - p)) (-(log (1 - p) + 1)) p := by
    have hs : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by
      simpa using (hasDerivAt_id' p).const_sub (1:ℝ)
    have := hs.mul (hs.log hq)
    exact this.congr_deriv (by field_simp; ring)
  have := (e1.add e2).const_mul (-2 : ℝ)
  exact this.congr_deriv (by ring)

/-- Second derivative on `(0,1)`. -/
theorem wrightFisherDiffusionTime_hasDerivAt_deriv {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (fun p => -2 * (log p - log (1 - p))) (-2 * (1 / p + 1 / (1 - p))) p := by
  have hq : (1 - p) ≠ 0 := by linarith
  have hs : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by
    simpa using (hasDerivAt_id' p).const_sub (1:ℝ)
  have := ((hasDerivAt_log h0.ne').sub (hs.log hq)).const_mul (-2 : ℝ)
  exact this.congr_deriv (by field_simp; ring)

/-- Lines 4349–4357: `m_*` solves `p(1-p) m_*''(p) = -2` on `(0,1)` with
`m_*(0) = m_*(1) = 0`, takes values in `ℝ_+` on `[0,1]`, and it is the unique
solution: every `f` continuous on `[0,1]`, twice differentiable on `(0,1)`,
with `p(1-p) f''(p) = -2` there and `f(0) = f(1) = 0`, equals `m_*` on `[0,1]`. -/
theorem source_wrightFisher_diffusion_boundary_problem :
    (∀ p ∈ Ioo (0:ℝ) 1, HasDerivAt wrightFisherDiffusionTime (-2 * (log p - log (1 - p))) p ∧
      HasDerivAt (fun p => -2 * (log p - log (1 - p))) (-2 * (1 / p + 1 / (1 - p))) p ∧
      p * (1 - p) * (-2 * (1 / p + 1 / (1 - p))) = -2) ∧
    wrightFisherDiffusionTime 0 = 0 ∧ wrightFisherDiffusionTime 1 = 0 ∧
    (∀ p ∈ Icc (0:ℝ) 1, 0 ≤ wrightFisherDiffusionTime p) ∧
    ∀ (f f' f'' : ℝ → ℝ), ContinuousOn f (Icc 0 1) →
      (∀ p ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' p) p) →
      (∀ p ∈ Ioo (0:ℝ) 1, HasDerivAt f' (f'' p) p) →
      (∀ p ∈ Ioo (0:ℝ) 1, p * (1 - p) * f'' p = -2) →
      f 0 = 0 → f 1 = 0 → ∀ p ∈ Icc (0:ℝ) 1, f p = wrightFisherDiffusionTime p := by
  refine ⟨fun p hp => ⟨wrightFisherDiffusionTime_hasDerivAt hp.1 hp.2,
      wrightFisherDiffusionTime_hasDerivAt_deriv hp.1 hp.2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have : (1 - p) ≠ 0 := by linarith [hp.2]
    have : p ≠ 0 := hp.1.ne'
    field_simp; ring
  · simp [wrightFisherDiffusionTime]
  · simp [wrightFisherDiffusionTime]
  · intro p hp
    unfold wrightFisherDiffusionTime
    have := mul_log_nonpos hp.1 hp.2
    have := mul_log_nonpos (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    nlinarith
  · intro f f' f'' hfc hf hf' hode h0 h1
    -- `g = f - m_*` has zero second derivative on `(0,1)`
    let g := fun p => f p - wrightFisherDiffusionTime p
    let g' := fun p => f' p - -2 * (log p - log (1 - p))
    have hg : ∀ p ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' p) p := fun p hp =>
      (hf p hp).sub (wrightFisherDiffusionTime_hasDerivAt hp.1 hp.2)
    have hg' : ∀ p ∈ Ioo (0:ℝ) 1, HasDerivAt g' 0 p := by
      intro p hp
      have h := (hf' p hp).sub (wrightFisherDiffusionTime_hasDerivAt_deriv hp.1 hp.2)
      refine h.congr_deriv ?_
      have e := hode p hp
      have hpq : p * (1 - p) ≠ 0 := mul_ne_zero hp.1.ne' (by linarith [hp.2])
      have : f'' p = -2 / (p * (1 - p)) := (eq_div_iff hpq).mpr (by linarith)
      rw [this]
      have : (1 - p) ≠ 0 := by linarith [hp.2]
      have : p ≠ 0 := hp.1.ne'
      field_simp; ring
    -- `g'` is constant on `(0,1)`
    have hconst : ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1, g' a = g' b := by
      have key : ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1, a < b → g' a = g' b := by
        intro a ha b hb hab
        have hsub : Icc a b ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo ha.1 hb.2
        obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g' (fun _ => (0:ℝ)) hab
          (fun x hx => (hg' x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hg' x (hsub (Ioo_subset_Icc_self hx)))
        have : g' b - g' a = 0 := by
          have hne : b - a ≠ 0 := by linarith
          field_simp at he; linarith
        linarith
      intro a ha b hb
      rcases lt_trichotomy a b with h | h | h
      · exact key a ha b hb h
      · rw [h]
      · exact (key b hb a ha h).symm
    set c := g' (1/2) with hc
    have hhalf : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
    -- `h = g - c x` is constant on `[0,1]`
    let h := fun p => g p - c * p
    have hgc : ContinuousOn g (Icc 0 1) :=
      hfc.sub wrightFisherDiffusionTime_continuous.continuousOn
    have hhc : ContinuousOn h (Icc 0 1) := hgc.sub (continuousOn_const.mul continuousOn_id)
    have hh : ∀ p ∈ Ioo (0:ℝ) 1, HasDerivAt h 0 p := by
      intro p hp
      have := (hg p hp).sub ((hasDerivAt_id' p).const_mul c)
      refine this.congr_deriv ?_
      rw [hconst p hp (1/2) hhalf]; ring
    have hzero : ∀ p ∈ Icc (0:ℝ) 1, h p = h 0 := by
      intro p hp
      rcases hp.1.lt_or_eq with hp0 | hp0
      · obtain ⟨d, hd, he⟩ := exists_hasDerivAt_eq_slope h (fun _ => (0:ℝ)) hp0
          (hhc.mono (Icc_subset_Icc le_rfl hp.2))
          (fun x hx => hh x ⟨hx.1, lt_of_lt_of_le hx.2 hp.2⟩)
        have hne : p - 0 ≠ 0 := by linarith
        field_simp at he; linarith
      · rw [← hp0]
    have h00 : h 0 = 0 := by simp [h, g, h0, wrightFisherDiffusionTime]
    have h11 : h 1 = -c := by simp [h, g, h1, wrightFisherDiffusionTime]
    have hc0 : c = 0 := by
      have := hzero 1 ⟨zero_le_one, le_rfl⟩
      rw [h11, h00] at this; linarith
    intro p hp
    have := hzero p hp
    rw [h00] at this
    simp only [h, g, hc0, zero_mul, sub_zero] at this
    linarith

/-- Lines 4358–4360, numerical part: `d m_*(1/2) = 2 log 2 · d` and
`1.386 < 2 log 2 < 1.387` (so `2 log 2 ≈ 1.39`). -/
theorem source_wrightFisher_diffusion_half (d : ℝ) :
    d * wrightFisherDiffusionTime (1/2) = 2 * log 2 * d ∧
    1.386 < 2 * log 2 ∧ 2 * log 2 < 1.387 := by
  refine ⟨?_, by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩
  unfold wrightFisherDiffusionTime
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, one_div, log_inv]
  ring

/-- Lines 4358–4360, the scale near the boundary: for every `d ≥ 2`,
`2 log d ≤ d m_*(1/d) ≤ 2 log d + 2`; in particular `d m_*(1/d) / (2 log d) → 1`. -/
theorem source_wrightFisher_diffusion_boundary_scale :
    (∀ d : ℝ, 2 ≤ d → 2 * log d ≤ d * wrightFisherDiffusionTime (1/d) ∧
      d * wrightFisherDiffusionTime (1/d) ≤ 2 * log d + 2) ∧
    Tendsto (fun d : ℝ => d * wrightFisherDiffusionTime (1/d) / (2 * log d)) atTop (𝓝 1) := by
  have key (d : ℝ) (hd : 2 ≤ d) : d * wrightFisherDiffusionTime (1/d) =
      2 * log d + 2 * ((d - 1) * log (d / (d - 1))) := by
    have hd0 : d ≠ 0 := by linarith
    have hd1 : d - 1 ≠ 0 := by linarith
    unfold wrightFisherDiffusionTime
    rw [show (1:ℝ) - 1/d = (d-1)/d by field_simp, one_div, log_inv,
      log_div hd1 hd0, log_div hd0 hd1]
    field_simp
    ring
  have bounds (d : ℝ) (hd : 2 ≤ d) : 0 ≤ (d - 1) * log (d / (d - 1)) ∧
      (d - 1) * log (d / (d - 1)) ≤ 1 := by
    have hd1 : 0 < d - 1 := by linarith
    have hpos : 0 < d / (d - 1) := div_pos (by linarith) hd1
    constructor
    · exact mul_nonneg hd1.le (log_nonneg (by rw [le_div_iff₀ hd1]; linarith))
    · have := log_le_sub_one_of_pos hpos
      have e : d / (d - 1) - 1 = 1 / (d - 1) := by field_simp; ring
      rw [e] at this
      calc (d - 1) * log (d / (d - 1)) ≤ (d - 1) * (1 / (d - 1)) :=
            mul_le_mul_of_nonneg_left this hd1.le
        _ = 1 := by field_simp
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [key d hd]; have := bounds d hd; constructor <;> linarith
  · -- `d m_*(1/d) / (2 log d) = 1 + r(d) / log d` with `0 ≤ r ≤ 1`
    have hlog : Tendsto (fun d : ℝ => (log d)⁻¹) atTop (𝓝 0) :=
      tendsto_log_atTop.inv_tendsto_atTop
    have hr : Tendsto (fun d : ℝ => ((d - 1) * log (d / (d - 1))) * (log d)⁻¹) atTop (𝓝 0) := by
      apply squeeze_zero' ?_ ?_ hlog
      · filter_upwards [eventually_ge_atTop (3:ℝ)] with d hd
        have hl : 0 < log d := log_pos (by linarith)
        exact mul_nonneg (bounds d (by linarith)).1 (inv_nonneg.mpr hl.le)
      · filter_upwards [eventually_ge_atTop (3:ℝ)] with d hd
        have hl : 0 < log d := log_pos (by linarith)
        have := bounds d (by linarith)
        calc ((d - 1) * log (d / (d - 1))) * (log d)⁻¹ ≤ 1 * (log d)⁻¹ :=
              mul_le_mul_of_nonneg_right this.2 (inv_nonneg.mpr hl.le)
          _ = (log d)⁻¹ := one_mul _
    have := (tendsto_const_nhds (x := (1:ℝ))).add hr
    rw [add_zero] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop (3:ℝ)] with d hd
    have hl : 0 < log d := log_pos (by linarith)
    rw [key d (by linarith)]
    field_simp

end ProSto.Markov
