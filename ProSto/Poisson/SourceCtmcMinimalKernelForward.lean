import ProSto.Poisson.SourceCtmcMinimalKernel

/-! Last-jump decomposition of the minimal kernel (forward integral equation), no rate bound. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace ProSto.Poisson

variable {E : Type*} [Countable E]
variable (lam : E → ℝ) (K : E → E → ℝ≥0∞)

/-- Weight of the last jump `z → y` followed by holding at `y` during `r`:
`λ(z)K(z,y)e^{-λ(y)r}`. -/
def ctmcLastWeight (z y : E) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lam z) * K z y * ENNReal.ofReal (Real.exp (-(lam y * r)))

theorem ctmcLastWeight_measurable (z y : E) : Measurable (fun r => ctmcLastWeight lam K z y r) :=
  measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).ennreal_ofReal

theorem lintegral_Ioc_translate (F : ℝ → ℝ≥0∞) (s t : ℝ) :
    ∫⁻ u in Ioc 0 (t - s), F u = ∫⁻ v in Ioc s t, F (v - s) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_sub_right_eq_self _ s]
  congr 1
  funext v
  simp only [indicator, mem_Ioc]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Last-jump recursion:
`P^{(n+1)}_t(x,y) = ∫_{(0,t]} ∑_z P^{(n)}_u(x,z) λ(z)K(z,y) e^{-λ(y)(t-u)} du`. -/
theorem ctmcMinTerm_last (hlam : ∀ x, 0 < lam x) (n : ℕ) :
    ∀ t, 0 ≤ t → ∀ x y, ctmcMinTerm lam K (n + 1) t x y =
      ∫⁻ u in Ioc 0 t, ∑' z, ctmcMinTerm lam K n u x z * ctmcLastWeight lam K z y (t - u) := by
  induction n with
  | zero =>
    intro t ht x y
    rw [ctmcMinTerm_succ]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [tsum_eq_single y (fun z hz => by simp [ctmcMinTerm_zero, hz]),
      tsum_eq_single x (fun z hz => by simp [ctmcMinTerm_zero, Ne.symm hz])]
    simp only [ctmcMinTerm_zero, ite_true, ctmcLastWeight, exponentialPDF_of_pos' hs.1]
    rw [ENNReal.ofReal_mul (hlam x).le]
    ring
  | succ n ih =>
    intro t ht x y
    set c : E → ℝ → ℝ≥0∞ := fun z r => ctmcLastWeight lam K z y r with hc
    have hcm : ∀ z, Measurable (c z) := fun z => ctmcLastWeight_measurable lam K z y
    -- the integrand on the triangle
    set G : ℝ → ℝ → ℝ≥0∞ := fun s v => exponentialPDF (lam x) s *
      ∑' w, K x w * ∑' z, ctmcMinTerm lam K n (v - s) w z * c z (t - v) with hG
    have hGm : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by
      refine ((measurable_exponentialPDF' _).comp measurable_fst).mul ?_
      refine Measurable.tsum fun w => measurable_const.mul ?_
      refine Measurable.tsum fun z => ?_
      exact ((ctmcMinTerm_measurable lam K n w z).comp (measurable_snd.sub measurable_fst)).mul
        ((hcm z).comp (measurable_const.sub measurable_snd))
    set T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t} with hT
    have hTm : MeasurableSet T := by
      rw [hT, Set.setOf_and, Set.setOf_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    set H : ℝ × ℝ → ℝ≥0∞ := T.indicator (fun p => G p.1 p.2) with hH
    have hHm : Measurable H := hGm.indicator hTm
    -- left-hand side as an iterated integral `ds dv`
    have hL : ctmcMinTerm lam K (n + 2) t x y = ∫⁻ s, ∫⁻ v, H (s, v) := by
      rw [ctmcMinTerm_succ, ← lintegral_indicator measurableSet_Ioc]
      congr 1
      funext s
      by_cases hs : s ∈ Ioc 0 t
      · rw [indicator_of_mem hs]
        have hts : 0 ≤ t - s := by linarith [hs.2]
        have hstep : ∀ w, ctmcMinTerm lam K (n + 1) (t - s) w y =
            ∫⁻ v in Ioc s t, ∑' z, ctmcMinTerm lam K n (v - s) w z * c z (t - v) := by
          intro w
          rw [ih (t - s) hts w y, lintegral_Ioc_translate]
          refine setLIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
          simp only [hc, show t - s - (v - s) = t - v by ring]
        simp_rw [hstep]
        have hm : ∀ w, Measurable (fun v => ∑' z, ctmcMinTerm lam K n (v - s) w z * c z (t - v)) :=
          fun w => Measurable.tsum fun z =>
            ((ctmcMinTerm_measurable lam K n w z).comp (measurable_id.sub measurable_const)).mul
              ((hcm z).comp (measurable_const.sub measurable_id))
        simp_rw [← lintegral_const_mul _ (hm _)]
        rw [← lintegral_tsum (fun w => ((hm w).const_mul _).aemeasurable),
          ← lintegral_const_mul _ (Measurable.tsum fun w => (hm w).const_mul _),
          ← lintegral_indicator measurableSet_Ioc]
        congr 1
        funext v
        simp only [indicator, hH, hT, mem_Ioc, mem_setOf_eq, hG]
        by_cases hv : s < v ∧ v ≤ t
        · rw [if_pos hv, if_pos ⟨hs.1, hv.1, hv.2⟩]
        · rw [if_neg hv, if_neg (fun h => hv ⟨h.2.1, h.2.2⟩)]
      · rw [indicator_of_notMem hs]
        symm
        refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
        exact Eventually.of_forall fun v => indicator_of_notMem
          (fun (h : (s, v) ∈ T) => by
            simp only [hT, mem_setOf_eq] at h
            exact hs ⟨h.1, le_trans h.2.1.le h.2.2⟩) _
    -- right-hand side as an iterated integral `dv ds`
    have hR : ∫⁻ u in Ioc 0 t, ∑' z, ctmcMinTerm lam K (n + 1) u x z * c z (t - u) =
        ∫⁻ v, ∫⁻ s, H (s, v) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      congr 1
      funext v
      by_cases hv : v ∈ Ioc 0 t
      · rw [indicator_of_mem hv]
        simp_rw [ctmcMinTerm_succ]
        have hm : ∀ z, Measurable (fun s => exponentialPDF (lam x) s *
            ∑' w, K x w * ctmcMinTerm lam K n (v - s) w z) :=
          fun z => ctmcMinTerm_integrand_measurable lam K n x z v
        simp_rw [← lintegral_mul_const _ (hm _)]
        rw [← lintegral_tsum (fun z => ((hm z).mul_const _).aemeasurable)]
        rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := v)),
          ← lintegral_indicator measurableSet_Ioo]
        congr 1
        funext s
        simp only [indicator, hH, hT, mem_Ioo, mem_setOf_eq, hG]
        by_cases hs : 0 < s ∧ s < v
        · rw [if_pos hs, if_pos ⟨hs.1, hs.2, hv.2⟩]
          simp_rw [mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun w => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun z => ?_
          ring
        · rw [if_neg hs, if_neg (fun h => hs ⟨h.1, h.2.1⟩)]
      · rw [indicator_of_notMem hv]
        symm
        refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
        exact Eventually.of_forall fun s => indicator_of_notMem
          (fun (h : (s, v) ∈ T) => by
            simp only [hT, mem_setOf_eq] at h
            exact hv ⟨h.1.trans h.2.1, h.2.2⟩) _
    rw [hL, hR]
    exact lintegral_lintegral_swap hHm.aemeasurable

/-- Forward (last-jump) integral equation for the minimal kernel:
`P̄_t(x,y) = 1_{x=y}e^{-λ(y)t} + ∫_{(0,t]} ∑_z P̄_u(x,z) λ(z)K(z,y) e^{-λ(y)(t-u)} du`. -/
theorem ctmcMinKernel_forward_integral (hlam : ∀ x, 0 < lam x) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    ctmcMinKernel lam K t x y = ctmcMinTerm lam K 0 t x y +
      ∫⁻ u in Ioc 0 t, ∑' z, ctmcMinKernel lam K u x z * ctmcLastWeight lam K z y (t - u) := by
  unfold ctmcMinKernel
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  simp_rw [ctmcMinTerm_last lam K hlam _ t ht x y]
  have hm : ∀ n, Measurable (fun u => ∑' z, ctmcMinTerm lam K n u x z *
      ctmcLastWeight lam K z y (t - u)) := fun n => Measurable.tsum fun z =>
    (ctmcMinTerm_measurable lam K n x z).mul
      ((ctmcLastWeight_measurable lam K z y).comp (measurable_const.sub measurable_id))
  rw [← lintegral_tsum (fun n => (hm n).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun z => ENNReal.tsum_mul_right

end ProSto.Poisson
