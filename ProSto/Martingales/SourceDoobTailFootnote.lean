import ProSto.Martingales.SourceDoobMaximalProof

/-!
# The moment/tail footnote in the proof of Doob's maximal inequality

Source: `ch-martingales.tex`, proof of `doobmaxineq`, lines 1553–1567, with the
footnote “Le théorème de Fubini–Tonelli donne
`E(U(|X|)) - U(0) = E ∫_0^{|X|} U'(r) dr = ∫_0^∞ U'(r) P(|X| ≥ r) dr`.”

Reading of the footnote. `U'` is the derivative of `U`, and the first equality
is the fundamental theorem of calculus `U(x) - U(0) = ∫_0^x U'`; we therefore
take `U` continuous on `[0,∞)`, differentiable on `(0,∞)` with derivative `U'`
integrable on every `[0,t]` (the conditions under which `∫_0^{|X|} U'` and the
first equality make sense). Under these conditions the footnote is proved in
every case where its right-hand side has a meaning:

* `source_tail_footnote_tonelli` (Tonelli, `U' ≥ 0`, the case used in the
  proof with `U(r) = r^p`): the three quantities agree in `[0,∞]`, with no
  integrability assumption; if moreover `U(|X|) ∈ L¹` the real identity holds.
* `source_tail_footnote_fubini` (Fubini, signed `U'`): if
  `∫_0^∞ |U'(r)| P(|X| ≥ r) dr < ∞`, then `U(|X|) ∈ L¹`, all three quantities
  are finite Lebesgue integrals, and they are equal in `ℝ`.
* `source_tail_footnote_extended` (signed `U'`, extended values): writing
  `T± = ∫_0^∞ U'(r)^± P(|X| ≥ r) dr ∈ [0,∞]` and `Y = U(|X|) - U(0)`, one has
  always `E(Y⁺) + T⁻ = T⁺ + E(Y⁻)` in `[0,∞]`; hence whenever the right-hand
  side `T⁺ - T⁻` of the footnote is defined (one of `T±` finite), the
  expectation `E(Y) = E(Y⁺) - E(Y⁻)` is defined in `[-∞,+∞]` and equals it.

The non-footnote statements of lines 1553–1561 are re-exported from the
accepted module `SourceDoobMaximalProof` (`source_doob_lp_proof_opening`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

private theorem aestronglyMeasurable_Ioi_of_local
    (g : ℝ → ℝ) (hgi : ∀ t, 0 < t → IntervalIntegrable g volume 0 t) :
    AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := by
  have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hx, by linarith⟩
    · rintro ⟨n, hx, -⟩; exact hx
  rw [hU, aestronglyMeasurable_iUnion_iff]
  intro n
  exact ((hgi _ (by positivity)).1).aestronglyMeasurable

/-- Footnote of lines 1563–1566, Fubini case (signed `U'`): under absolute
convergence of `∫_0^∞ |U'(r)| P(|X| ≥ r) dr`, the three members are finite and equal. -/
theorem source_tail_footnote_fubini
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (U g : ℝ → ℝ)
    (hUc : ContinuousOn U (Ici 0)) (hUd : ∀ t, 0 < t → HasDerivAt U (g t) t)
    (hgi : ∀ t, 0 < t → IntervalIntegrable g volume 0 t)
    (hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |g r| * μ {ω | r ≤ |Z ω|}) < ∞) :
    (∀ ω, U |Z ω| - U 0 = ∫ r in (0 : ℝ)..|Z ω|, g r) ∧
    Integrable (fun ω => U |Z ω|) μ ∧
    Integrable (fun ω => ∫ r in (0 : ℝ)..|Z ω|, g r) μ ∧
    IntegrableOn (fun r => g r * μ.real {ω | r ≤ |Z ω|}) (Ioi 0) ∧
    (∫ ω, U |Z ω| ∂μ) - U 0 = ∫ ω, (∫ r in (0 : ℝ)..|Z ω|, g r) ∂μ ∧
    (∫ ω, (∫ r in (0 : ℝ)..|Z ω|, g r) ∂μ) =
      ∫ r in Ioi (0 : ℝ), g r * μ.real {ω | r ≤ |Z ω|} := by
  -- fundamental theorem of calculus, pathwise
  have hftc : ∀ ω, U |Z ω| - U 0 = ∫ r in (0 : ℝ)..|Z ω|, g r := by
    intro ω
    rcases (abs_nonneg (Z ω)).eq_or_lt with h | h
    · rw [← h]; simp
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (abs_nonneg _)
        (hUc.mono Icc_subset_Ici_self) (fun x hx => hUd x hx.1) (hgi _ h)).symm
  -- the product integrand
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (Ω × ℝ) := {q | q.2 ≤ |Z q.1|}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (continuous_abs.measurable.comp (hZ.comp measurable_fst))
  let F : Ω × ℝ → ℝ := S.indicator (fun q => g q.2)
  have hgm : AEStronglyMeasurable g ν := aestronglyMeasurable_Ioi_of_local g hgi
  have hFm : AEStronglyMeasurable F (μ.prod ν) := (hgm.comp_snd).indicator hS
  have hsec : ∀ r, MeasurableSet {ω | r ≤ |Z ω|} := fun r =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp hZ)
  have hFint : Integrable F (μ.prod ν) := by
    refine ⟨hFm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hFm.enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) hfin
    refine lintegral_congr fun r => ?_
    have : ∀ ω, ‖F (ω, r)‖ₑ = {ω | r ≤ |Z ω|}.indicator (fun _ => ENNReal.ofReal |g r|) ω := by
      intro ω
      by_cases h : r ≤ |Z ω|
      · simp [F, S, h, Set.indicator, Real.enorm_eq_ofReal_abs]
      · simp [F, S, h, Set.indicator]
    simp only [this]
    rw [lintegral_indicator_const (hsec r)]
  -- inner integrals
  have hinner_r : ∀ ω, (∫ r, F (ω, r) ∂ν) = ∫ r in (0 : ℝ)..|Z ω|, g r := by
    intro ω
    have : (fun r => F (ω, r)) = (Iic |Z ω|).indicator g := by
      funext r; by_cases h : r ≤ |Z ω| <;> simp [F, S, h, Set.indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      intervalIntegral.integral_of_le (abs_nonneg _)]
  have hinner_ω : ∀ r, (∫ ω, F (ω, r) ∂μ) = g r * μ.real {ω | r ≤ |Z ω|} := by
    intro r
    have : (fun ω => F (ω, r)) = {ω | r ≤ |Z ω|}.indicator (fun _ => g r) := by
      funext ω; by_cases h : r ≤ |Z ω| <;> simp [F, S, h, Set.indicator]
    rw [this, integral_indicator_const _ (hsec r), smul_eq_mul, mul_comm]
  have hleft : Integrable (fun ω => ∫ r in (0 : ℝ)..|Z ω|, g r) μ := by
    have := hFint.integral_prod_left
    simpa only [hinner_r] using this
  have hright : Integrable (fun r => g r * μ.real {ω | r ≤ |Z ω|}) ν := by
    have := hFint.integral_prod_right
    simpa only [hinner_ω] using this
  have hU : Integrable (fun ω => U |Z ω|) μ := by
    have h := hleft.add (integrable_const (U 0))
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, ← hftc]; ring
  have hswap := integral_integral_swap (f := fun ω r => F (ω, r)) hFint
  simp only [hinner_r, hinner_ω] at hswap
  refine ⟨hftc, hU, hleft, hright, ?_, hswap⟩
  rw [← show (∫ ω, (U |Z ω| - U 0) ∂μ) = (∫ ω, U |Z ω| ∂μ) - U 0 by
    rw [integral_sub hU (integrable_const _)]; simp]
  simp only [hftc]


/-- Footnote of lines 1563–1566, Tonelli case (`U' ≥ 0`), in `[0,∞]`
(re-export of the accepted `source_tail_integral_formula`). -/
theorem source_tail_footnote_tonelli
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : AEMeasurable Z μ) (U g : ℝ → ℝ)
    (hUc : ContinuousOn U (Ici 0)) (hUd : ∀ t, 0 < t → HasDerivAt U (g t) t)
    (hg : ∀ t, 0 < t → 0 ≤ g t) (hgi : ∀ t, 0 < t → IntervalIntegrable g volume 0 t) :
    (∀ ω, U |Z ω| - U 0 = ∫ r in (0 : ℝ)..|Z ω|, g r) ∧
    (∫⁻ ω, ENNReal.ofReal (U |Z ω| - U 0) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..|Z ω|, g r) ∂μ ∧
    (∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..|Z ω|, g r) ∂μ) =
      ∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r) ∧
    (Integrable (fun ω => U |Z ω|) μ →
      (∫ ω, U |Z ω| ∂μ) - U 0 =
        (∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r)).toReal) :=
  source_tail_integral_formula μ Z hZ U g hUc hUd hg hgi

private theorem ennreal_ereal_sub_of_add_eq (a b c d : ℝ≥0∞) (h : a + b = c + d)
    (hfin : (b ≠ ⊤ ∧ d ≠ ⊤) ∨ (a ≠ ⊤ ∧ c ≠ ⊤)) :
    (a : EReal) - d = (c : EReal) - b := by
  rcases hfin with ⟨hb, hd⟩ | ⟨ha, hc⟩
  · lift b to ℝ≥0 using hb
    lift d to ℝ≥0 using hd
    by_cases ha : a = ⊤
    · have hc : c = ⊤ := by
        by_contra hc
        have : c + d ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hc, ENNReal.coe_ne_top⟩
        rw [← h, ha, top_add] at this; exact this rfl
      subst ha; subst hc
      simp only [EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real]
      rw [EReal.top_sub_coe, EReal.top_sub_coe]
    · have hc : c ≠ ⊤ := by
        intro hc
        have : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, ENNReal.coe_ne_top⟩
        rw [h, hc, top_add] at this; exact this rfl
      lift a to ℝ≥0 using ha
      lift c to ℝ≥0 using hc
      have h' : (a : ℝ) + b = c + d := by exact_mod_cast h
      simp only [EReal.coe_nnreal_eq_coe_real]
      rw [← EReal.coe_sub, ← EReal.coe_sub]
      congr 1; linarith
  · lift a to ℝ≥0 using ha
    lift c to ℝ≥0 using hc
    by_cases hb : b = ⊤
    · have hd : d = ⊤ := by
        by_contra hd
        have : c + d ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hd⟩
        rw [← h, hb, add_top] at this; exact this rfl
      subst hb; subst hd
      simp only [EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real]
      rw [EReal.sub_top, EReal.sub_top]
    · have hd : d ≠ ⊤ := by
        intro hd
        have : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hb⟩
        rw [h, hd, add_top] at this; exact this rfl
      lift b to ℝ≥0 using hb
      lift d to ℝ≥0 using hd
      have h' : (a : ℝ) + b = c + d := by exact_mod_cast h
      simp only [EReal.coe_nnreal_eq_coe_real]
      rw [← EReal.coe_sub, ← EReal.coe_sub]
      congr 1; linarith

private theorem ofReal_sub_add_identity (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ENNReal.ofReal (A - B) + ENNReal.ofReal B = ENNReal.ofReal A + ENNReal.ofReal (-(A - B)) := by
  rcases le_total B A with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -(A - B) ≤ 0), add_zero,
      ← ENNReal.ofReal_add (by linarith) hB]
    congr 1; ring
  · rw [ENNReal.ofReal_of_nonpos (by linarith : A - B ≤ 0), zero_add,
      ← ENNReal.ofReal_add hA (by linarith)]
    congr 1; ring

/-- Footnote of lines 1563–1566, signed `U'` with extended values. With
`Y = U(|X|) - U(0)` and `T± = ∫_0^∞ U'(r)^± P(|X| ≥ r) dr ∈ [0,∞]`:
`E(Y⁺) + T⁻ = T⁺ + E(Y⁻)` always; if `T⁻ < ∞` then `E(Y⁻) < ∞`, if `T⁺ < ∞` then
`E(Y⁺) < ∞`, and whenever one of `T±` is finite (i.e. the footnote's right-hand
side `∫_0^∞ U'(r) P(|X| ≥ r) dr = T⁺ - T⁻` is defined in `[-∞,∞]`),
`E(Y) := E(Y⁺) - E(Y⁻) = T⁺ - T⁻` in `[-∞,+∞]`. -/
theorem source_tail_footnote_extended
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : AEMeasurable Z μ) (U g : ℝ → ℝ)
    (hUc : ContinuousOn U (Ici 0)) (hUd : ∀ t, 0 < t → HasDerivAt U (g t) t)
    (hgi : ∀ t, 0 < t → IntervalIntegrable g volume 0 t) :
    (∀ ω, U |Z ω| - U 0 = ∫ r in (0 : ℝ)..|Z ω|, g r) ∧
    (∫⁻ ω, ENNReal.ofReal (U |Z ω| - U 0) ∂μ) +
        (∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (-g r)) =
      (∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r)) +
        ∫⁻ ω, ENNReal.ofReal (-(U |Z ω| - U 0)) ∂μ ∧
    ((∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (-g r)) ≠ ⊤ →
      (∫⁻ ω, ENNReal.ofReal (-(U |Z ω| - U 0)) ∂μ) ≠ ⊤) ∧
    ((∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r)) ≠ ⊤ →
      (∫⁻ ω, ENNReal.ofReal (U |Z ω| - U 0) ∂μ) ≠ ⊤) ∧
    ((∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r)) ≠ ⊤ ∨
        (∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (-g r)) ≠ ⊤ →
      ((∫⁻ ω, ENNReal.ofReal (U |Z ω| - U 0) ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-(U |Z ω| - U 0)) ∂μ : ℝ≥0∞) : EReal) =
        ((∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r) : ℝ≥0∞) : EReal) -
          ((∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (-g r) : ℝ≥0∞) : EReal)) := by
  have hftc : ∀ ω, U |Z ω| - U 0 = ∫ r in (0 : ℝ)..|Z ω|, g r := by
    intro ω
    rcases (abs_nonneg (Z ω)).eq_or_lt with h | h
    · rw [← h]; simp
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (abs_nonneg _)
        (hUc.mono Icc_subset_Ici_self) (fun x hx => hUd x hx.1) (hgi _ h)).symm
  set gp : ℝ → ℝ := fun r => max (g r) 0 with hgp
  set gm : ℝ → ℝ := fun r => max (-g r) 0 with hgm
  have hgp' : gp = fun r => (g r + |g r|) / 2 := by
    funext r; simp only [hgp]
    rcases le_total 0 (g r) with h' | h'
    · rw [max_eq_left h', abs_of_nonneg h']; ring
    · rw [max_eq_right h', abs_of_nonpos h']; ring
  have hgm' : gm = fun r => (|g r| - g r) / 2 := by
    funext r; simp only [hgm]
    rcases le_total 0 (g r) with h' | h'
    · rw [max_eq_right (by linarith), abs_of_nonneg h']; ring
    · rw [max_eq_left (by linarith), abs_of_nonpos h']; ring
  have hgpi : ∀ t, 0 < t → IntervalIntegrable gp volume 0 t := fun t ht => by
    rw [hgp']; exact ((hgi t ht).add (hgi t ht).abs).div_const 2
  have hgmi : ∀ t, 0 < t → IntervalIntegrable gm volume 0 t := fun t ht => by
    rw [hgm']; exact ((hgi t ht).abs.sub (hgi t ht)).div_const 2
  have hsplit : ∀ ω, U |Z ω| - U 0 =
      (∫ r in (0 : ℝ)..|Z ω|, gp r) - ∫ r in (0 : ℝ)..|Z ω|, gm r := by
    intro ω
    rw [hftc ω]
    rcases (abs_nonneg (Z ω)).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [← intervalIntegral.integral_sub (hgpi _ h) (hgmi _ h)]
      congr 1; funext r; simp only [hgp, hgm]
      rcases le_total 0 (g r) with h' | h'
      · rw [max_eq_left h', max_eq_right (by linarith)]; ring
      · rw [max_eq_right h', max_eq_left (by linarith)]; ring
  have hA0 : ∀ ω, 0 ≤ ∫ r in (0 : ℝ)..|Z ω|, gp r := fun ω =>
    intervalIntegral.integral_nonneg (abs_nonneg _) fun r _ => le_max_right _ _
  have hB0 : ∀ ω, 0 ≤ ∫ r in (0 : ℝ)..|Z ω|, gm r := fun ω =>
    intervalIntegral.integral_nonneg (abs_nonneg _) fun r _ => le_max_right _ _
  have hlayer_p := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := fun ω => |Z ω|) (g := gp) (ae_of_all _ fun ω => abs_nonneg _) hZ.abs hgpi
    (ae_of_all _ fun t => le_max_right _ _)
  have hlayer_m := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := fun ω => |Z ω|) (g := gm) (ae_of_all _ fun ω => abs_nonneg _) hZ.abs hgmi
    (ae_of_all _ fun t => le_max_right _ _)
  have hofp : ∀ r, ENNReal.ofReal (gp r) = ENNReal.ofReal (g r) := fun r => by
    simp only [hgp, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  have hofm : ∀ r, ENNReal.ofReal (gm r) = ENNReal.ofReal (-g r) := fun r => by
    simp only [hgm, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  simp only [hofp] at hlayer_p
  simp only [hofm] at hlayer_m
  -- measurability of `Y = U(|X|) - U(0)`
  set V : ℝ → ℝ := fun x => U (max x 0) with hV
  have hVc : Continuous V := hUc.comp_continuous (continuous_id.max continuous_const)
    (fun x => mem_Ici.mpr (le_max_right _ _))
  have hY : AEMeasurable (fun ω => U |Z ω| - U 0) μ := by
    have : (fun ω => U |Z ω| - U 0) = fun ω => V |Z ω| - U 0 := by
      funext ω; simp [hV]
    rw [this]; exact (hVc.measurable.comp_aemeasurable hZ.abs).sub_const _
  set Tp := ∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r) with hTp
  set Tm := ∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (-g r) with hTm
  set Ep := ∫⁻ ω, ENNReal.ofReal (U |Z ω| - U 0) ∂μ with hEp
  set Em := ∫⁻ ω, ENNReal.ofReal (-(U |Z ω| - U 0)) ∂μ with hEm
  have hYm : AEMeasurable (fun ω => ENNReal.ofReal (-(U |Z ω| - U 0))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hY.neg
  have hkey : Ep + Tm = Tp + Em := by
    rw [hEp, hEm, ← hlayer_p, ← hlayer_m,
      ← lintegral_add_left' hY.ennreal_ofReal, ← lintegral_add_right' _ hYm]
    refine lintegral_congr fun ω => ?_
    simp only [hsplit ω]
    exact ofReal_sub_add_identity _ _ (hA0 ω) (hB0 ω)
  have hEm_le : Em ≤ Tm := by
    rw [hEm, ← hlayer_m]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    rw [hsplit ω]; linarith [hA0 ω]
  have hEp_le : Ep ≤ Tp := by
    rw [hEp, ← hlayer_p]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    rw [hsplit ω]; linarith [hB0 ω]
  refine ⟨hftc, hkey, fun h => ne_top_of_le_ne_top h hEm_le,
    fun h => ne_top_of_le_ne_top h hEp_le, fun h => ?_⟩
  refine ennreal_ereal_sub_of_add_eq Ep Tm Tp Em hkey ?_
  rcases h with h | h
  · exact Or.inr ⟨ne_top_of_le_ne_top h hEp_le, h⟩
  · exact Or.inl ⟨h, ne_top_of_le_ne_top h hEm_le⟩

/-- Lines 1553–1561 (non-footnote part of the occurrence), re-export of the
accepted `source_doob_lp_proof_opening`: left inequality by monotonicity, the
case `E(X_n^p) = ∞`, `E(X_k^p) ≤ E(X_n^p)` and `X*_n ∈ Lᵖ` when `E(X_n^p) < ∞`,
and `r P(X*_n ≥ r) ≤ E(X_n 1_{X*_n ≥ r})` for every `r > 0`. -/
theorem source_doob_lp_proof_opening_tail_occurrence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (Finset.range (n + 1)).sup (fun k => ∫⁻ ω, ENNReal.ofReal (X k ω ^ p) ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ ∧
    ((∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) = ∞ →
      (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ∧
    (Integrable (fun ω => X n ω ^ p) μ →
      (∀ k ≤ n, Integrable (fun ω => X k ω ^ p) μ ∧ ∫ ω, X k ω ^ p ∂μ ≤ ∫ ω, X n ω ^ p ∂μ) ∧
      MemLp (doobFiniteMaximum X n) (ENNReal.ofReal p) μ) ∧
    (∀ r : ℝ, 0 < r → r * μ.real {ω | r ≤ doobFiniteMaximum X n ω} ≤
      ∫ ω, X n ω * Set.indicator {ω | r ≤ doobFiniteMaximum X n ω} (fun _ => (1 : ℝ)) ω ∂μ) :=
  source_doob_lp_proof_opening μ ℱ X hX hNonneg n p hp

end ProSto.Martingales
