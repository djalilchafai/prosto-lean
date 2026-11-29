import ProSto.Brownian.SourceWienerStepPathEstimates
import ProSto.Brownian.SourceWienerContinuousMartingaleVersion
import ProSto.Martingales.ContinuousLocalSourceDeterministicStop

/-! English D33/D34. A naturally adapted representative of a genuine
truncated integral can have discontinuous paths, although a sequence of
continuous step integrals converges uniformly to its continuous modification. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

private def jumpLocation (x : ℝ) : ℝ := 1 + (1 + Real.exp x)⁻¹

private lemma jumpLocation_mem (x : ℝ) : jumpLocation x ∈ Ioo (1:ℝ) 2 := by
  have hp := Real.exp_pos x
  have h : (1 + Real.exp x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨by unfold jumpLocation; exact lt_add_of_pos_right _ (inv_pos.mpr (by positivity)), by unfold jumpLocation; linarith⟩

private lemma jumpLocation_injective : Function.Injective jumpLocation := by
  intro x y h
  unfold jumpLocation at h
  exact Real.exp_injective (add_left_cancel (inv_inj.mp (add_left_cancel h)))

theorem english_wiener_raw_version_boundary {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    let F := sourceWienerIntegralFiltration B hm
    let f := sourceWienerTimeVector 2
    let a : SourceWienerStepCoefficients := Finsupp.single 2 1
    let Z := sourceWienerStepPath P B hB hm a
    sourceWienerStepIntegrand a = f ∧
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
      (∀ t, M t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) ∧
      (∀ᵐ ω ∂P, ¬ Continuous (fun t => M t ω)) ∧
      (∀ t, (fun ω => Z ω t) =ᵐ[P] M t) ∧
      (∀ ω, Continuous (Z ω) ∧ TendstoUniformly (fun (_ : ℕ) t => Z ω t) (Z ω) atTop) ∧
      (∀ᵐ ω ∂P, ∃ t : ℝ≥0, t < 2 ∧ Z ω t ≠ M t ω) ∧
      ∃ V : SourceWienerHilbert → Ω → ℝ,
        (∀ g, V g =ᵐ[P] sourceWienerVariable P B hB g) ∧
        ∀ t, V (sourceWienerPast t f) = M t := by
  classical
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let f := sourceWienerTimeVector 2
  let F := sourceWienerIntegralFiltration B hm
  let a : SourceWienerStepCoefficients := Finsupp.single 2 1
  let Z := sourceWienerStepPath P B hB hm a
  let L := fun ω => jumpLocation (B 1 ω)
  let J := fun (t : ℝ≥0) (ω : Ω) => if (t:ℝ) = L ω then (1:ℝ) else 0
  let M := fun (t : ℝ≥0) (ω : Ω) => B (min t 2) ω + J t ω
  have ha : sourceWienerStepIntegrand a = f := by simp [a,f,sourceWienerStepIntegrand]
  have hL (r : ℝ) : ∀ᵐ ω ∂P, r ≠ L ω := by
    by_cases hr : ∃ x, r = jumpLocation x
    · obtain ⟨x,rfl⟩ := hr
      let := nullSingletonClass_gaussianReal (μ := 0) (by norm_num : (1:ℝ≥0) ≠ 0)
      have hl := (hB.toIsPreBrownianReal.hasLaw_eval 1).measure_eq (p := fun y => y = x) (by measurability)
      have hz : ∀ᵐ ω ∂P, B 1 ω ≠ x := by rw [ae_iff]; simpa using hl
      exact hz.mono (fun ω h he => h (jumpLocation_injective he.symm))
    · exact Eventually.of_forall fun ω h => hr ⟨B 1 ω,h⟩
  have hraw (t) : M t =ᵐ[P] B (min t 2) :=
    (hL t).mono fun ω h => by simp [M,J,h]
  have hBpast (s t : ℝ≥0) (hst : s ≤ t) : Measurable[F t] (B s) := by
    apply (comap_measurable (B s)).mono _ le_rfl
    change MeasurableSpace.comap (B s) inferInstance ≤ ⨆ j ≤ t,MeasurableSpace.comap (B j) inferInstance
    exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)
  have had : StronglyAdapted F M := by
    intro t
    apply ((hBpast _ _ (min_le_left t 2)).add _).stronglyMeasurable
    by_cases ht : t < 1
    · have he : J t = 0 := funext (fun ω => ite_eq_right (ne_of_lt
        ((show (t:ℝ) < 1 from ht).trans (jumpLocation_mem _).1)))
      rw [he]
      exact measurable_const
    · have hLm : Measurable[F t] L := by
        exact (measurable_const.add (measurable_const.add (hBpast 1 t (le_of_not_gt ht)).exp).inv)
      exact Measurable.ite (measurableSet_eq_fun measurable_const hLm) measurable_const measurable_const
  have hBt (t) : B (min t 2) =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f) := by
    change B (min t 2) =ᵐ[P] (sourceWienerIntegral P B hB (sourceWienerPast t (sourceWienerTimeVector 2)) : Ω → ℝ)
    rw [sourceWienerPast_time,sourceWienerIntegral_time]
    exact (sourceWienerBrownianLp_ae P B hB _).symm
  have hMX (t) := (hraw t).trans (hBt t)
  have hM := (sourceWienerMartingale_isMartingale P B hB hm f).congr had
    (fun t => (sourceWienerMartingale_ae P B hB hm f t).trans (hMX t).symm)
  have hZ (t) : (fun ω => Z ω t) =ᵐ[P] M t :=
    (ha ▸ sourceWienerStepPath_ae P B hB hm a t).trans (hMX t).symm
  have hglobal := (source_wiener_continuous_step_paths P B hB hm a).2.2
  have hEZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = B (min t 2) ω := hglobal.mono (fun ω h t => by
    simpa [a] using h t)
  refine ⟨ha,M,hM,hMX,?_,hZ,fun ω => ⟨(Z ω).continuous,(fun u hu => Eventually.of_forall (fun _ _ => refl_mem_uniformity hu))⟩,?_,?_⟩
  · filter_upwards [hB.cont] with ω hb
    intro hc
    let τ : ℝ≥0 := ⟨L ω,(by have h := (jumpLocation_mem (B 1 ω)).1; dsimp [L]; linarith)⟩
    have hdiff : Continuous (fun t => J t ω) := by
      have h := hc.sub (hb.comp (continuous_id.min (continuous_const (y := (2:ℝ≥0)))))
      change Continuous (fun t => (B (min t 2) ω + J t ω) - B (min t 2) ω) at h
      simpa only [add_sub_cancel_left] using h
    have hzero : J 0 ω = 0 := by
      have h := (jumpLocation_mem (B 1 ω)).1
      exact ite_eq_right (show ((0:ℝ≥0):ℝ) ≠ L ω by dsimp [L]; linarith)
    have hone : J τ ω = 1 := ite_eq_left rfl
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ τ from bot_le) hdiff.continuousOn
      (show (1/2:ℝ) ∈ Icc (J 0 ω) (J τ ω) by rw [hzero,hone]; constructor <;> norm_num)
    change (if (r:ℝ) = L ω then (1:ℝ) else 0) = 1/2 at hr
    split at hr <;> norm_num at hr
  · filter_upwards [hEZ] with ω he
    let τ : ℝ≥0 := ⟨L ω,(by have h := (jumpLocation_mem (B 1 ω)).1; dsimp [L]; linarith)⟩
    exact ⟨τ,(jumpLocation_mem _).2,by rw [he]; change B (min τ 2) ω ≠ B (min τ 2) ω + (if (τ:ℝ) = L ω then 1 else 0); rw [ite_eq_left (show (τ:ℝ) = L ω from rfl)]; linarith⟩

  · have hcompatible (s t : ℝ≥0) (hst : sourceWienerPast s f = sourceWienerPast t f) : M s = M t := by
      change sourceWienerPast s (sourceWienerTimeVector 2) = sourceWienerPast t (sourceWienerTimeVector 2) at hst
      simp only [sourceWienerPast_time] at hst
      have htime : min s 2 = min t 2 := by
        apply Subtype.ext
        have h := congrArg (fun x : SourceWienerHilbert => inner ℝ x x) hst
        change ((min s 2 : ℝ≥0) : ℝ) = ((min t 2 : ℝ≥0) : ℝ)
        change inner ℝ (sourceWienerTimeVector (min s 2)) (sourceWienerTimeVector (min s 2)) =
          inner ℝ (sourceWienerTimeVector (min t 2)) (sourceWienerTimeVector (min t 2)) at h
        rw [sourceWienerTimeVector_inner, sourceWienerTimeVector_inner, min_self, min_self] at h
        exact h
      by_cases hs : s < 2
      · have ht : t < 2 := by
          by_contra! hn
          rw [min_eq_left hs.le,min_eq_right hn] at htime
          exact hs.ne htime
        have he : s=t := by simpa only [min_eq_left hs.le,min_eq_left ht.le] using htime
        rw [he]
      · have hs' : 2 ≤ s := le_of_not_gt hs
        have ht : 2 ≤ t := by rw [min_eq_right hs'] at htime; exact htime.le.trans (min_le_left _ _)
        funext ω
        have hloc := (jumpLocation_mem (B 1 ω)).2
        have hls : (s:ℝ) ≠ L ω := ne_of_gt (hloc.trans_le (show (2:ℝ) ≤ s from hs'))
        have hlt : (t:ℝ) ≠ L ω := ne_of_gt (hloc.trans_le (show (2:ℝ) ≤ t from ht))
        simp [M,J,hls,hlt,min_eq_right hs',min_eq_right ht]
    let V := fun g : SourceWienerHilbert => if h : ∃ t, sourceWienerPast t f = g then M h.choose else sourceWienerVariable P B hB g
    refine ⟨V, fun g => ?_, fun t => ?_⟩
    · by_cases h : ∃ t, sourceWienerPast t f = g
      · simp only [V,dite_eq_left h]
        exact (hMX h.choose).trans (Filter.EventuallyEq.of_eq (congrArg (sourceWienerVariable P B hB) h.choose_spec))
      · simp only [V,dite_eq_right h]; exact EventuallyEq.rfl
    · have h : ∃ s, sourceWienerPast s f = sourceWienerPast t f := ⟨t,rfl⟩
      change V (sourceWienerPast t f) = M t
      simp only [V,dite_eq_left h]
      exact hcompatible _ _ h.choose_spec

end ProSto.Brownian
