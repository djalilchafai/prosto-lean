import ProSto.Basics.SourceCharacteristicFunctionProperties
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Remaining characteristic-function items of ch-rappels.tex lines 413–460:
multiplicativity over independent sums (item 6) and the converse of item 7:
if `φ_X` is `n` times differentiable at `0`, then `X` has a moment of order
`n` if `n` is even and of order `n - 1` if `n` is odd. -/
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology

noncomputable section

namespace ProSto.Basics.CFConverse


lemma two_sub_two_cos_ge {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 / 2 ≤ 2 - 2 * Real.cos u := by
  have h := Real.cos_bound hu
  have hu2 : u ^ 2 ≤ 1 := by
    have := sq_abs u; have := abs_nonneg u; nlinarith
  have h1 : |u| ^ 4 ≤ u ^ 2 := by
    have e : |u| ^ 4 = (u ^ 2) ^ 2 := by rw [← sq_abs u]; ring
    rw [e]; nlinarith [sq_nonneg u]
  have := (abs_le.mp h).2
  nlinarith

lemma integrand_eq (w : ℝ → ℝ) (h x : ℝ) :
    (w x : ℂ) * exp (h * x * I) + (w x : ℂ) * exp ((-h:ℝ) * x * I) - 2 * ((w x : ℂ) * exp ((0:ℝ) * x * I))
      = ((w x * (2 * Real.cos (h * x) - 2) : ℝ) : ℂ) := by
  push_cast
  rw [two_cos]
  simp only [zero_mul, Complex.exp_zero]
  ring_nf

lemma integrable_w_exp {μ : Measure ℝ} (w : ℝ → ℝ) (hw : Integrable w μ) (t : ℝ) :
    Integrable (fun x : ℝ => (w x : ℂ) * exp (t * x * I)) μ := by
  refine Integrable.mono' hw.norm ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun x => ?_
    rw [show (t:ℂ) * x * I = ((t * x : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
      Complex.norm_exp_ofReal_mul_I]
    simp


/-- Second symmetric difference of `ψ(t)=∫ w(x) e^{itx} dμ(x)`. -/
lemma symm_diff_eq {μ : Measure ℝ} (w : ℝ → ℝ) (hw : Integrable w μ) (h : ℝ) :
    (∫ x, (w x : ℂ) * exp (h * x * I) ∂μ) + (∫ x, (w x : ℂ) * exp ((-h:ℝ) * x * I) ∂μ)
      - 2 * (∫ x, (w x : ℂ) * exp ((0:ℝ) * x * I) ∂μ)
      = ((∫ x, w x * (2 * Real.cos (h * x) - 2) ∂μ : ℝ) : ℂ) := by
  have i1 : Integrable (fun x : ℝ => (w x : ℂ) * exp (h * x * I)
      + (w x : ℂ) * exp ((-h:ℝ) * x * I)) μ :=
    (integrable_w_exp w hw _).add (integrable_w_exp w hw _)
  have i2 : Integrable (fun x : ℝ => 2 * ((w x : ℂ) * exp ((0:ℝ) * x * I))) μ :=
    (integrable_w_exp w hw _).const_mul _
  rw [← integral_add (integrable_w_exp w hw _) (integrable_w_exp w hw _), ← integral_const_mul,
    ← integral_sub i1 i2, ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x => integrand_eq w h x)

/-- Quadratic bound on the second symmetric difference from differentiability of `ψ` near `0`
and of `ψ'` at `0`. -/
lemma quadratic_bound (ψ : ℝ → ℂ) (hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ ψ t)
    (hd0 : DifferentiableAt ℝ (deriv ψ) 0) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → ‖ψ h + ψ (-h) - 2 * ψ 0‖ ≤ C * h ^ 2 := by
  set L := deriv (deriv ψ) 0
  have ho := hasDerivAt_iff_isLittleO.mp hd0.hasDerivAt
  have hb := ho.def (c := 1) one_pos
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp (hd.and hb)
  refine ⟨2 + 2 * ‖L‖, δ, hδ, fun h hh => ?_⟩
  have mem : ∀ s ∈ Metric.closedBall (0:ℝ) |h|, dist s 0 < δ ∧ dist (-s) 0 < δ := by
    intro s hs
    rw [Metric.mem_closedBall] at hs
    refine ⟨lt_of_le_of_lt hs hh, ?_⟩
    rw [Real.dist_eq] at hs ⊢; simpa [abs_neg] using lt_of_le_of_lt hs hh
  have hder : ∀ s ∈ Metric.closedBall (0:ℝ) |h|,
      HasDerivWithinAt (fun u => ψ u + ψ (-u) - 2 * ψ 0) (deriv ψ s - deriv ψ (-s))
        (Metric.closedBall (0:ℝ) |h|) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem s hs
    have a := (hP h1).1.hasDerivAt
    have b : HasDerivAt (fun u => ψ (-u)) (-deriv ψ (-s)) s := by
      have := HasDerivAt.comp_const_sub (a := 0) (x := s)
        (show HasDerivAt ψ (deriv ψ (0 - s)) (0 - s) by rw [zero_sub]; exact (hP h2).1.hasDerivAt)
      simpa using this
    have := (a.add b).sub_const (2 * ψ 0)
    convert this.hasDerivWithinAt using 1
  have hbound : ∀ s ∈ Metric.closedBall (0:ℝ) |h|,
      ‖deriv ψ s - deriv ψ (-s)‖ ≤ (2 + 2 * ‖L‖) * |h| := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem s hs
    have e1 := (hP h1).2
    have e2 := (hP h2).2
    simp only [sub_zero, one_mul, Real.norm_eq_abs] at e1 e2
    have hs' : |s| ≤ |h| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
    have key : deriv ψ s - deriv ψ (-s) = (deriv ψ s - deriv ψ 0 - s • L)
        - (deriv ψ (-s) - deriv ψ 0 - (-s) • L) + (2 * s) • L := by
      simp only [neg_smul, mul_smul]; rw [two_smul]; abel
    rw [key]
    calc _ ≤ ‖deriv ψ s - deriv ψ 0 - s • L‖ + ‖deriv ψ (-s) - deriv ψ 0 - (-s) • L‖
          + ‖(2 * s) • L‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ |s| + |s| + 2 * |s| * ‖L‖ := by
          gcongr
          · simpa [abs_neg] using e2
          · rw [norm_smul, Real.norm_eq_abs, abs_mul]; norm_num
      _ ≤ _ := by nlinarith [norm_nonneg L, abs_nonneg s]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_closedBall _ _) (x := 0) (y := h)
    (Metric.mem_closedBall_self (abs_nonneg h)) (by simp [Metric.mem_closedBall])
  simp only [neg_zero, sub_zero] at this
  have e0 : ψ 0 + ψ 0 - 2 * ψ 0 = 0 := by ring
  rw [e0, sub_zero, Real.norm_eq_abs] at this
  calc _ ≤ _ := this
    _ = (2 + 2 * ‖L‖) * h ^ 2 := by rw [mul_assoc, ← sq_abs h]; ring


/-- Second-moment criterion: if `ψ(t)=∫ w(x) e^{itx} dμ(x)` is differentiable near `0` and `ψ'`
is differentiable at `0`, then `x² w(x)` is integrable (second symmetric differences and
monotone convergence). -/
lemma integrable_sq_mul {μ : Measure ℝ} (w : ℝ → ℝ) (hwm : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw : Integrable w μ)
    (hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun t : ℝ => ∫ x, (w x : ℂ) * exp (t * x * I) ∂μ) t)
    (hd0 : DifferentiableAt ℝ (deriv (fun t : ℝ => ∫ x, (w x : ℂ) * exp (t * x * I) ∂μ)) 0) :
    Integrable (fun x => x ^ 2 * w x) μ := by
  obtain ⟨C, δ, hδ, hC⟩ := quadratic_bound _ hd hd0
  have key : ∀ h : ℝ, |h| < δ → ∫ x, w x * (2 - 2 * Real.cos (h * x)) ∂μ ≤ C * h ^ 2 := by
    intro h hh
    have e := symm_diff_eq w hw h
    have hc := hC h hh
    beta_reduce at hc
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hc
    have : ∫ x, w x * (2 - 2 * Real.cos (h * x)) ∂μ = -∫ x, w x * (2 * Real.cos (h * x) - 2) ∂μ := by
      rw [← integral_neg]; congr 1; funext x; ring
    rw [this]
    exact (neg_le_abs _).trans hc
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  have hN0pos : (0:ℝ) < N0 := lt_trans (by positivity) hN0
  set F : ℝ → ENNReal := fun x => ENNReal.ofReal (x ^ 2 * w x)
  have hFm : Measurable F := by fun_prop
  set f : ℕ → ℝ → ENNReal := fun n => (Icc (-(n:ℝ)) n).indicator F
  have hfm : ∀ n, Measurable (f n) := fun n => hFm.indicator measurableSet_Icc
  have hmono : Monotone f := by
    intro m n hmn x
    exact indicator_le_indicator_of_subset
      (Icc_subset_Icc (by simp [hmn]) (by exact_mod_cast hmn)) (fun _ => bot_le) x
  have hsup : (fun x => ⨆ n, f n x) = F := by
    funext x
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    refine le_iSup_of_le n (le_of_eq ?_)
    simp only [f]
    rw [indicator_of_mem]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hbig : ∀ N : ℕ, N0 ≤ N → ∫⁻ x, f N x ∂μ ≤ ENNReal.ofReal (2 * C) := by
    intro N hN
    have hNpos : (0:ℝ) < N := lt_of_lt_of_le hN0pos (by exact_mod_cast hN)
    set h : ℝ := (N:ℝ)⁻¹
    have hh : |h| < δ := by
      rw [abs_of_pos (inv_pos.mpr hNpos)]
      have : 1 / δ < N := lt_of_lt_of_le hN0 (by exact_mod_cast hN)
      rw [div_lt_iff₀ hδ] at this
      rw [inv_lt_iff_one_lt_mul₀' hNpos]; linarith
    set G : ℝ → ℝ := fun x => 2 * (N:ℝ) ^ 2 * (w x * (2 - 2 * Real.cos (h * x)))
    have hGi : Integrable G μ := by
      refine Integrable.mono' (hw.const_mul (8 * (N:ℝ) ^ 2)) (by fun_prop) ?_
      refine Eventually.of_forall fun x => ?_
      have := Real.cos_le_one (h * x); have := Real.neg_one_le_cos (h * x)
      have := hw0 x
      have hc : 0 ≤ 2 - 2 * Real.cos (h * x) := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [G]; positivity)]
      simp only [G]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (N:ℝ)) this)
        (by linarith : 0 ≤ 2 + 2 * Real.cos (h * x))]
    have hG0 : ∀ x, 0 ≤ G x := by
      intro x; have := Real.cos_le_one (h * x); have := hw0 x
      have hc : 0 ≤ 2 - 2 * Real.cos (h * x) := by linarith
      simp only [G]; positivity
    have hle : ∀ x, f N x ≤ ENNReal.ofReal (G x) := by
      intro x
      simp only [f]
      by_cases hx : x ∈ Icc (-(N:ℝ)) N
      · rw [indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        have hu : |h * x| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
          rw [inv_mul_le_iff₀ hNpos, mul_one]; exact abs_le.mpr hx
        have c := two_sub_two_cos_ge hu
        have e : (h * x) ^ 2 * (N:ℝ) ^ 2 = x ^ 2 := by
          simp only [h]; field_simp
        have := hw0 x
        have k1 : x ^ 2 ≤ 2 * (N:ℝ) ^ 2 * (2 - 2 * Real.cos (h * x)) := by
          nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg (N:ℝ))]
        simp only [G]
        calc x ^ 2 * w x ≤ (2 * (N:ℝ) ^ 2 * (2 - 2 * Real.cos (h * x))) * w x :=
              mul_le_mul_of_nonneg_right k1 this
          _ = _ := by ring
      · rw [indicator_of_notMem hx]; exact bot_le
    calc ∫⁻ x, f N x ∂μ ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ := lintegral_mono hle
      _ = ENNReal.ofReal (∫ x, G x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hG0)).symm
      _ ≤ ENNReal.ofReal (2 * C) := by
          apply ENNReal.ofReal_le_ofReal
          simp only [G]
          rw [integral_const_mul]
          have k := key h hh
          have e : 2 * (N:ℝ) ^ 2 * (C * h ^ 2) = 2 * C := by simp only [h]; field_simp
          calc _ ≤ 2 * (N:ℝ) ^ 2 * (C * h ^ 2) := by gcongr
            _ = _ := e
  have hall : ∀ n, ∫⁻ x, f n x ∂μ ≤ ENNReal.ofReal (2 * C) := by
    intro n
    exact (lintegral_mono (hmono (le_max_left n N0))).trans (hbig _ (le_max_right n N0))
  have hF : ∫⁻ x, F x ∂μ ≤ ENNReal.ofReal (2 * C) := by
    rw [← hsup, lintegral_iSup hfm hmono]
    exact iSup_le hall
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by
    have := hw0 x; positivity)]
  exact lt_of_le_of_lt hF ENNReal.ofReal_lt_top


/-- Even-order induction: `n = 2k` derivatives of `charFun μ` at `0` give a moment of
order `2k`. -/
lemma even_moment (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ)
    (hev : ∀ j, j + 1 < 2 * k → ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (iteratedDeriv j (charFun μ)) t)
    (h0 : ∀ j, j < 2 * k → DifferentiableAt ℝ (iteratedDeriv j (charFun μ)) 0) :
    MemLp id ((2 * k : ℕ) : ENNReal) μ := by
  induction k with
  | zero => simpa using memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  | succ k ih =>
    have hk := ih (fun j hj => hev j (by omega)) (fun j hj => h0 j (by omega))
    set w : ℝ → ℝ := fun x => x ^ (2 * k)
    have hw0 : ∀ x, 0 ≤ w x := fun x => (even_two_mul k).pow_nonneg x
    have hw : Integrable w μ := by
      refine hk.integrable_norm_pow'.congr (Eventually.of_forall fun x => ?_)
      simp [w, Real.norm_eq_abs, (even_two_mul k).pow_abs]
    set ψ : ℝ → ℂ := fun t => ∫ x, (w x : ℂ) * exp (t * x * I) ∂μ
    set c : ℂ := I ^ (2 * k)
    have hc : c ≠ 0 := pow_ne_zero _ I_ne_zero
    have hφ : iteratedDeriv (2 * k) (charFun μ) = fun t => c * ψ t := by
      funext t
      rw [iteratedDeriv_charFun hk]
      simp [ψ, w, c]
    have hψ : ψ = fun t => c⁻¹ * iteratedDeriv (2 * k) (charFun μ) t := by
      funext t; rw [hφ]; field_simp
    have hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ ψ t := by
      filter_upwards [hev (2 * k) (by omega)] with t ht
      rw [hψ]; exact ht.const_mul _
    have hd0 : DifferentiableAt ℝ (deriv ψ) 0 := by
      rw [hψ, deriv_const_mul_field']
      have := h0 (2 * k + 1) (by omega)
      rw [iteratedDeriv_succ] at this
      exact this.const_mul _
    have hint := integrable_sq_mul w (by fun_prop) hw0 hw hd hd0
    have hp : ((2 * (k + 1) : ℕ) : ENNReal) ≠ 0 := by simp
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id hp (ENNReal.natCast_ne_top _)]
    refine hint.congr (Eventually.of_forall fun x => ?_)
    simp only [w, id, ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
      (even_two_mul (k + 1)).pow_abs]
    ring

end ProSto.Basics.CFConverse

namespace ProSto.Basics
open ProSto.Basics.CFConverse

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Item 6, multiplicativity step: for independent random vectors the characteristic
function of the sum is the product (two summands, and any finite independent family);
identical laws then give the displayed `n`th power. -/
theorem source_independent_sum_characteristic_product {d : ℕ}
    (X Y : Ω → EuclideanSpace ℝ (Fin d)) (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) :
    (∀ t, charFun (P.map (fun ω => X ω + Y ω)) t = charFun (P.map X) t * charFun (P.map Y) t) ∧
    ∀ (n : ℕ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)), (∀ i, Measurable (Z i)) →
      iIndepFun Z P →
      ∀ t, charFun (P.map (fun ω => ∑ i, Z i ω)) t = ∏ i, charFun (P.map (Z i)) t := by
  refine ⟨fun t => ?_, fun n Z hZ hi => (source_independent_sum_characteristic P Z hZ hi).1⟩
  rw [hXY.charFun_map_fun_add_eq_mul hX.aemeasurable hY.aemeasurable, Pi.mul_apply]

/-- Converse of item 7 (ch-rappels.tex lines 444–446). "`φ_X` is `n` times differentiable at
`0`" is taken in its usual (weakest) sense: the derivatives `φ_X^{(j)}`, `j + 1 < n`, exist on a
neighbourhood of `0` (so `φ_X^{(n-1)}` is defined near `0`) and `φ_X^{(j)}` is differentiable at
`0` for `j < n`. Conclusion: `X` has a finite absolute moment of order `2⌊n/2⌋`, i.e. of order
`n` when `n` is even and of order `n - 1` when `n` is odd. -/
theorem source_characteristic_derivative_converse (X : Ω → ℝ) (hm : Measurable X) (n : ℕ)
    (hev : ∀ j, j + 1 < n → ∀ᶠ t in 𝓝 0,
      DifferentiableAt ℝ (iteratedDeriv j (charFun (P.map X))) t)
    (h0 : ∀ j, j < n → DifferentiableAt ℝ (iteratedDeriv j (charFun (P.map X))) 0) :
    MemLp X ((2 * (n / 2) : ℕ) : ENNReal) P ∧ (Even n → MemLp X (n : ENNReal) P) ∧
      (Odd n → MemLp X ((n - 1 : ℕ) : ENNReal) P) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hμ := even_moment (P.map X) (n / 2) (fun j hj => hev j (by omega)) (fun j hj => h0 j (by omega))
  have hX : MemLp X ((2 * (n / 2) : ℕ) : ENNReal) P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mp hμ
  refine ⟨hX, fun he => ?_, fun ho => ?_⟩
  · rwa [Nat.two_mul_div_two_of_even he] at hX
  · rwa [Nat.two_mul_odd_div_two (Nat.odd_iff.mp ho)] at hX

omit [IsProbabilityMeasure P] in
/-- Consistency of the hypothesis with item 7: a `C^n` characteristic function (e.g. when
`X ∈ L^n`) satisfies the differentiability hypotheses of the converse. -/
theorem source_characteristic_differentiable_times_of_contDiff (X : Ω → ℝ) (n : ℕ)
    (h : ContDiff ℝ n (charFun (P.map X))) :
    (∀ j, j + 1 < n → ∀ᶠ t in 𝓝 0,
      DifferentiableAt ℝ (iteratedDeriv j (charFun (P.map X))) t) ∧
    (∀ j, j < n → DifferentiableAt ℝ (iteratedDeriv j (charFun (P.map X))) 0) :=
  ⟨fun j hj => Eventually.of_forall fun t =>
      h.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < n)) t,
    fun j hj => h.differentiable_iteratedDeriv j (by exact_mod_cast hj) 0⟩

end ProSto.Basics
