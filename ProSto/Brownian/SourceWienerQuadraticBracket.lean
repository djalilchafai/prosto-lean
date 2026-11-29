import ProSto.Brownian.SourceWienerClockPathLaw
import ProSto.Martingales.DoobDecompositionBracket
import ProSto.Martingales.ContinuousLocalL2BracketIdentification
import ProSto.Martingales.ContinuousLocalL2GridEnergy

/-! The deterministic Wiener energy clock is the intrinsic bracket and
the quadratic variation along all meshes in the original filtration. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Martingales
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

private lemma conditional_square_increment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (h2 : ∀ r, MemLp (M r) 2 P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[(fun ω => (M t ω - M s ω)^2) | F s] =ᵐ[P] P[(fun ω => (M t ω)^2-(M s ω)^2) | F s] := by
  let q : ℕ → ℝ≥0 := fun n => if n = 0 then s else t
  have hq : Monotone q := by intro n m h; by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp_all [q]
  let G : Filtration ℕ mΩ := ⟨fun n => F (q n),fun _ _ h => F.mono (hq h),fun n => F.le _⟩
  have hN : Martingale (fun n => M (q n)) G P := ⟨fun n => hM.1 _, fun n m h => hM.2 _ _ (hq h)⟩
  simpa only [obliqueBracketIncrement,G,q, ite_true, ite_false, Nat.succ_ne_zero, Nat.zero_add] using
    obliqueBracketIncrement_eq_condExp_square_sub G (fun n => M (q n)) hN (fun n => h2 _) 0

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_original_bracket (f : SourceWienerHilbert) {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M (sourceWienerIntegralFiltration B hm) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (he : ∀ t, M t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) :
    let F := sourceWienerIntegralFiltration B hm
    let A := fun t (_ : Ω) => (sourceWienerEnergyClock f t : ℝ)
    IsSourceContinuousBracket F P M A ∧ IsSourceContinuousQuadraticVariation F P M A ∧
    Martingale (fun t ω => (M t ω)^2 - A t ω) F P := by
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let F := sourceWienerIntegralFiltration B hm
  let A := fun t => (sourceWienerEnergyClock f t : ℝ)
  let X := sourceWienerVariable P B hB
  let z := fun t ω => (M t ω)^2
  have h2 (t) : MemLp (M t) 2 P := (Lp.memLp _).ae_eq (he t).symm
  have hmz (t) : StronglyMeasurable[F t] (z t) := (hM.1 t).pow 2
  have hz (t) : Integrable (z t) P := (h2 t).integrable_sq
  have haz (t) : (∫ ω, z t ω ∂P) = A t := by
    have h := sourceWienerIntegral_product_integral P B hB (sourceWienerPast t f) (sourceWienerPast t f)
    exact (integral_congr_ae (show z t =ᵐ[P] fun ω => X (sourceWienerPast t f) ω * X (sourceWienerPast t f) ω by
      filter_upwards [he t] with ω hω; change (M t ω)^2 = _; rw [hω,pow_two])).trans
      (h.trans (by simpa only [min_self] using source_wiener_past_gram f t t))
  have hmart : Martingale (fun t ω => z t ω - A t) F P := by
    refine ⟨fun t => (hmz t).sub stronglyMeasurable_const, ?_⟩
    intro s t hst
    let g := sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f
    let J := X g
    let d := fun ω => (M t ω - M s ω)^2
    have hMJ (r) := (he r).trans (sourceWienerMartingale_ae P B hB hm f r).symm
    have hJ : d =ᵐ[P] fun ω => (J ω)^2 := by
      have hd := (source_wiener_future_decomposition P B hB hm f hst).2.1
      filter_upwards [hd,hMJ s,hMJ t] with ω hd hs ht
      change sourceWienerMartingale P B hB hm f t ω = sourceWienerMartingale P B hB hm f s ω + J ω at hd
      change (M t ω - M s ω)^2 = _
      rw [ht,hd,← hs,add_sub_cancel_left]
    have hmean : (∫ ω, (J ω)^2 ∂P) = A t - A s := by
      rw [← integral_congr_ae hJ]
      exact (continuousLocal_l2_increment_second_moment hM h2 hst).trans (congrArg₂ (·-·) (haz t) (haz s))
    have hJm : Measurable J := (Lp.stronglyMeasurable _).measurable
    have hind := (source_wiener_future_independence P B hB hm f s t).2
    have hcondJ := condExp_indep_eq hJm.comap_le (F.le s) ((comap_measurable J).pow_const 2).stronglyMeasurable hind
    have hcond : P[d | F s] =ᵐ[P] (fun _ => A t - A s) :=
      (condExp_congr_ae hJ).trans (hmean ▸ hcondJ)
    have hdiff : P[(fun ω => z t ω - z s ω) | F s] =ᵐ[P] (fun _ => A t - A s) :=
      (conditional_square_increment hM h2 hst).symm.trans hcond
    have hbreak := condExp_sub (hz t) (hz s) (F s)
    have hsub := condExp_sub (hz t) (integrable_const (μ := P) (A t)) (F s)
    have hzs := condExp_of_stronglyMeasurable (F.le s) (hmz s) (hz s)
    have hconst := condExp_const (μ := P) (F.le s) (A t)
    filter_upwards [hdiff,hbreak,hsub] with ω hd hb hh
    change P[z t - z s | F s] ω = A t - A s at hd
    change P[z t - z s | F s] ω = P[z t | F s] ω - P[z s | F s] ω at hb
    change P[z t - (fun _ => A t) | F s] ω = P[z t | F s] ω - P[(fun _ => A t) | F s] ω at hh
    change P[z t - (fun _ => A t) | F s] ω = z s ω - A s
    rw [hzs] at hb
    rw [hh,hconst]
    dsimp only
    linarith
  obtain ⟨h₀,hAc,hAm,_,_⟩ := source_wiener_energy_clock_properties f
  have hzm : M 0 =ᵐ[P] (0 : Ω → ℝ) := by
    apply (he 0).trans
    have h0 : sourceWienerPast 0 f = 0 := by
      apply Lp.ext
      filter_upwards [sourceWienerPast_ae 0 f,Lp.coeFn_zero ℝ 2 sourceWienerTimeMeasure] with r hr hz
      rw [hz, hr]; simp
    change (sourceWienerIntegral P B hB (sourceWienerPast 0 f) : Ω → ℝ) =ᵐ[P] 0
    rw [h0,map_zero]
    exact Lp.coeFn_zero _ _ _
  have hcA : Continuous A := NNReal.continuous_coe.comp hAc
  have hU := hmart.congr (g := fun t ω => (M t ω-M 0 ω)^2-A t)
    (fun t => (((hM.1 t).sub ((hM.1 0).mono (F.mono bot_le))).pow 2).sub stronglyMeasurable_const)
    (fun t => hzm.mono (fun ω hω => by change M 0 ω = 0 at hω; simp [z,hω]))
  have hb : IsSourceContinuousBracket F P M (fun t _ => A t) :=
    ⟨continuousSourceMartingale_isLocal hM hc, fun _ => stronglyMeasurable_const,
      Eventually.of_forall (fun _ => hcA), Eventually.of_forall (fun _ => congrArg NNReal.toReal h₀),
      Eventually.of_forall (fun _ _ _ h => hAm h),
      continuousSourceMartingale_isLocal hU (hc.mono (fun ω h => ((h.sub continuous_const).pow 2).sub hcA))⟩
  exact ⟨hb,continuousLocal_intrinsicBracket_actualQV _ _ _ _ hb,hmart⟩

theorem source_wiener_unit_interval_clock (T t : ℝ≥0) :
    sourceWienerEnergyClock (sourceWienerTimeVector T) t = min t T := by
  have h := source_wiener_past_gram (sourceWienerTimeVector T) t t
  simp only [sourceWienerPast_time,sourceWienerTimeVector_inner,min_self] at h
  exact Subtype.ext h.symm

include hB in
theorem source_wiener_driver_bracket :
    IsSourceContinuousBracket (sourceWienerIntegralFiltration B hm) P B (fun t _ => (t:ℝ)) := by
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let F := sourceWienerIntegralFiltration B hm
  have hBmart : Martingale B F P := by
    refine ⟨fun t => ?_, fun s t hst => ?_⟩
    · apply (comap_measurable (B t)).stronglyMeasurable.mono
      change MeasurableSpace.comap (B t) inferInstance ≤ ⨆ j ≤ t,MeasurableSpace.comap (B j) inferInstance
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    · simpa only [min_eq_left hst] using sourceWienerBrownian_condExp P B hB hm s t
  have hQ : Martingale (fun t ω => (B t ω)^2 - (t:ℝ)) F P := by
    refine ⟨fun t => ((hBmart.1 t).pow 2).sub stronglyMeasurable_const,?_⟩
    intro s t hst
    let N : ℝ≥0 → Ω → ℝ := fun r ω => B (min r t) ω
    have hN : Martingale N F P := continuousSourceMartingale_deterministic_stop hBmart t
    have he (r) : N r =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast r (sourceWienerTimeVector t)) := by
      change B (min r t) =ᵐ[P] (sourceWienerIntegral P B hB (sourceWienerPast r (sourceWienerTimeVector t)) : Ω → ℝ)
      rw [sourceWienerPast_time, sourceWienerIntegral_time]
      exact (sourceWienerBrownianLp_ae P B hB _).symm
    have hc : ∀ᵐ ω ∂P, Continuous (fun r => N r ω) := hB.cont.mono fun ω h => h.comp (continuous_id.min continuous_const)
    have h := (source_wiener_original_bracket P B hB hm (sourceWienerTimeVector t) hN hc he).2.2.2 s t hst
    simpa only [N,source_wiener_unit_interval_clock,min_self,min_eq_left hst] using h
  have hz := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hQc := hQ.congr (g := fun t ω => (B t ω - B 0 ω)^2 - (t:ℝ))
    (fun t => (((hBmart.1 t).sub ((hBmart.1 0).mono (F.mono bot_le))).pow 2).sub stronglyMeasurable_const)
    (fun t => hz.mono (fun ω hω => by change B 0 ω = 0 at hω; simp [hω]))
  exact ⟨continuousSourceMartingale_isLocal hBmart hB.cont, fun _ => stronglyMeasurable_const,
    Eventually.of_forall (fun _ => NNReal.continuous_coe), Eventually.of_forall (fun _ => rfl),
    Eventually.of_forall (fun _ _ _ h => h), continuousSourceMartingale_isLocal hQc
      (hB.cont.mono fun ω h => ((h.sub continuous_const).pow 2).sub NNReal.continuous_coe)⟩

theorem source_wiener_bracket_time_change (f : SourceWienerHilbert) :
    let F := sourceWienerIntegralFiltration B hm
    let A := sourceWienerEnergyClock f
    IsSourceContinuousBracket F P B (fun t _ => (t:ℝ)) ∧
    (∀ t, (A t:ℝ) = ∫ r in Ioc (0:ℝ) t, (f r)^2 ∂StieltjesFunction.id.measure) ∧
    Tendsto (fun t => (A t:ℝ)) atTop (𝓝 (‖f‖^2)) ∧
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
      (∀ t, M t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) ∧
      IsSourceContinuousBracket F P M (fun t _ => (A t:ℝ)) ∧
      IsSourceContinuousQuadraticVariation F P M (fun t _ => (A t:ℝ)) ∧
      ∃ U V : Ω → C(ℝ≥0,ℝ), Measurable U ∧ Measurable V ∧
        (∀ᵐ ω ∂P, ∀ t, U ω t = M t ω) ∧ (∀ᵐ ω ∂P, ∀ t, V ω t = B (A t) ω) ∧
        IdentDistrib U V P P := by
  obtain ⟨M,hM,he,U,V,hU,hV,hUM,hVB,hUV⟩ := source_wiener_clock_path_law P B hB hm f
  have hc := hUM.mono (fun ω h => (U ω).continuous.congr h)
  have hA := source_wiener_original_bracket P B hB hm f hM hc he
  exact ⟨source_wiener_driver_bracket P B hB hm, fun t => by rw [← Real.volume_eq_stieltjes_id]; rfl,
    (source_wiener_energy_clock_properties f).2.2.2.2, M,hM,he,hA.1,hA.2.1,U,V,hU,hV,hUM,hVB,hUV⟩

end ProSto.Brownian
