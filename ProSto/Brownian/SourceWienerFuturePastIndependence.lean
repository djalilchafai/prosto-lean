import ProSto.Brownian.WienerIntegralPropertiesFullSourceTheorem
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! The closed-interval Wiener integral from s to t is independent of the
entire Brownian natural past at s, on the original sample space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace ProSto.Brownian

private lemma time_ae_ne (s : ℝ≥0) : ∀ᵐ x ∂sourceWienerTimeMeasure, x ≠ (s : ℝ) :=
  ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (s : ℝ))

private lemma interval_split (f : SourceWienerHilbert) {s t : ℝ≥0} (hst : s ≤ t) :
    sourceWienerPast t f = sourceWienerPast s f +
      sourceWienerRestrict (Icc (s : ℝ) t) measurableSet_Icc f := by
  apply Lp.ext
  filter_upwards [sourceWienerPast_ae t f, sourceWienerPast_ae s f,
    sourceWienerRestrict_ae (Icc (s : ℝ) t) measurableSet_Icc f,
    Lp.coeFn_add (sourceWienerPast s f) (sourceWienerRestrict (Icc (s : ℝ) t) measurableSet_Icc f),
    time_ae_ne s] with x ht hs hi hsum hxs
  rw [ht, hsum]
  change _ = sourceWienerPast s f x + sourceWienerRestrict _ _ f x
  rw [hs,hi]
  have hst' : (s:ℝ) ≤ t := hst
  have hs0 : 0 ≤ (s:ℝ) := s.coe_nonneg
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · have hxt : x ≤ (t:ℝ) := hlt.le.trans hst'
    simp [Set.indicator, mem_Ioc, mem_Icc, hlt.le, hxt, not_le.mpr hlt]
  · have hx0 : 0 < x := hs0.trans_lt hgt
    simp [Set.indicator, mem_Ioc, mem_Icc, not_le.mpr hgt, hgt.le, hx0]


private lemma future_orthogonal (f : SourceWienerHilbert) (s t : ℝ≥0) (u : Iic s) :
    inner ℝ (sourceWienerRestrict (Icc (s : ℝ) t) measurableSet_Icc f)
      (sourceWienerTimeVector u) = 0 := by
  rw [sourceWienerHilbert_inner_integral]
  apply integral_eq_zero_of_ae
  have hu := indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
    (hμs := sourceWienerTimeMeasure_Ioc_finite 0 u) (c := (1 : ℝ))
  change (sourceWienerTimeVector u : ℝ → ℝ) =ᵐ[sourceWienerTimeMeasure] _ at hu
  filter_upwards [sourceWienerRestrict_ae (Icc (s : ℝ) t) measurableSet_Icc f, hu,
      time_ae_ne s] with x hx ht hxs
  rw [hx,ht]
  by_cases h : x ∈ Icc (s:ℝ) t
  · have hn : x ∉ Ioc ((0:ℝ≥0):ℝ) (((u : ℝ≥0):ℝ)) := by
      intro hh
      exact hxs (le_antisymm (hh.2.trans (show ((u.val:ℝ)) ≤ s from u.property)) h.1)
    rw [indicator_of_notMem hn, mul_zero]
    rfl
  · simp [indicator_of_notMem h]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_future_independence (f : SourceWienerHilbert) (s t : ℝ≥0) :
    let J := sourceWienerVariable P B hB (sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f)
    (∫ ω, J ω ∂P) = 0 ∧
      Indep (MeasurableSpace.comap J inferInstance) (sourceWienerIntegralFiltration B hm s) P := by
  let g := sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f
  let X := sourceWienerVariable P B hB
  let F : Unit ⊕ Iic s → SourceWienerHilbert := Sum.elim (fun _ => g) (fun u => sourceWienerTimeVector u)
  have he (u : Iic s) : X (sourceWienerTimeVector u) =ᵐ[P] B u := by
    change (sourceWienerIntegral P B hB (sourceWienerTimeVector u) : Ω → ℝ) =ᵐ[P] B u
    rw [sourceWienerIntegral_time]
    exact sourceWienerBrownianLp_ae P B hB _
  have hg : IsGaussianProcess (Sum.elim (fun _ : Unit => X g) (fun u : Iic s => B u)) P :=
    (sourceWienerVariable_isGaussianProcess P B hB F).congr (fun i => by
      cases i with
      | inl => exact EventuallyEq.rfl
      | inr u => exact he u)
  have hcov (u : Iic s) : covariance (X g) (B u) P = 0 := by
    have he' : covariance (X g) (B u) P = covariance (X g) (X (sourceWienerTimeVector u)) P := by
      simp only [covariance, integral_congr_ae (he u)]
      apply integral_congr_ae
      filter_upwards [he u] with ω hω
      rw [hω]
    exact he'.trans ((sourceWienerVariable_covariance P B hB _ _).trans (future_orthogonal f s t u))
  have hi := hg.indepFun_of_covariance_eq_zero (fun _ => (Lp.stronglyMeasurable _).aemeasurable)
    (fun u => (hm u).aemeasurable) (fun _ u => hcov u)
  refine ⟨sourceWienerVariable_integral P B hB _, ?_⟩
  change Indep _ (Filtration.natural B _ s) P
  rw [Filtration.natural_eq_comap]
  exact (hi.comp (measurable_pi_apply ()) measurable_id)

theorem source_wiener_future_decomposition (f : SourceWienerHilbert) {s t : ℝ≥0} (hst : s ≤ t) :
    let J := sourceWienerVariable P B hB (sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f)
    let M := sourceWienerMartingale P B hB hm f
    let F := sourceWienerIntegralFiltration B hm
    (∀ r, StronglyMeasurable[F r] (M r) ∧ M r =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast r f)) ∧
    M t =ᵐ[P] M s + J ∧ P[M t | F s] =ᵐ[P] (fun ω => M s ω + ∫ a, J a ∂P) ∧
    (fun ω => M s ω + ∫ a, J a ∂P) = M s := by
  let M := sourceWienerMartingale P B hB hm f
  let I := sourceWienerIntegral P B hB
  let g := sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f
  have hM := sourceWienerMartingale_isMartingale P B hB hm f
  have he := sourceWienerMartingale_ae P B hB hm f
  have ha : (I (sourceWienerPast t f) : Ω → ℝ) =ᵐ[P] I (sourceWienerPast s f) + (I g : Ω → ℝ) := by
    rw [interval_split f hst, map_add]
    exact Lp.coeFn_add _ _
  have hd : M t =ᵐ[P] M s + (I g : Ω → ℝ) := (he t).trans (ha.trans ((he s).symm.add EventuallyEq.rfl))
  dsimp only
  rw [sourceWienerVariable_integral]
  simp only [add_zero]
  exact ⟨fun r => ⟨hM.1 r, he r⟩, hd, hM.2 s t hst, trivial⟩

end ProSto.Brownian
