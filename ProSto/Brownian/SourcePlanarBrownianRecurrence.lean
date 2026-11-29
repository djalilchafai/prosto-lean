import ProSto.Brownian.SourcePlanarHeatVisits
import ProSto.Brownian.SourcePlanarCertainVisit
import ProSto.Brownian.EnglishBrownianInitialSourceResolution

/-! Planar Brownian motion returns to every neighborhood of the origin
arbitrarily late almost surely. Visits on the integer grid already suffice. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin 2 → ℝ}

private theorem planar_past_ball_upper (hB : IsFrenchSourceBrownian 2 P B) (r : ℝ)
    {s t : ℝ≥0} (hst : s<t) {E : Set Ω}
    (hE : MeasurableSet[Filtration.natural B (fun u => (hB.measurable u).stronglyMeasurable) s] E) :
    P.real (E ∩ (B t ⁻¹' planarVisitBall r)) ≤ P.real E * (planarVisitCoefficient r/ (t-s)) := by
  let F := Filtration.natural B (fun u => (hB.measurable u).stronglyMeasurable)
  let D := planarVisitBall r
  let f : (Fin 2 → ℝ) → ℝ := D.indicator 1
  let Y := fun ω => f (B t ω)
  have hD : MeasurableSet D := measurableSet_ball
  have hf : Measurable f := measurable_const.indicator hD
  have hb (z) : ‖f z‖ ≤ 1 := by by_cases hz : z ∈ D <;> simp [f,hz]
  have hY : Integrable Y P := (integrable_const (1:ℝ)).mono' (hf.comp (hB.measurable t)).aestronglyMeasurable
    (Eventually.of_forall fun ω => hb _)
  have hei : Y = (B t ⁻¹' D).indicator 1 := by
    ext ω
    by_cases hh : B t ω ∈ D <;> simp [Y,f,hh]
  have hset : ∫ ω in E, Y ω ∂P = P.real (E ∩ (B t ⁻¹' D)) := by
    rw [hei,setIntegral_indicator (hD.preimage (hB.measurable t))]
    change (∫ _ in E ∩ (B t ⁻¹' D), (1:ℝ) ∂P) = _
    simp [setIntegral_const]
  have he := hB.natural_Brownian_transition s t hst.le f hf 1 hb
  have hbd : ∀ᵐ ω ∂P, P[Y|F s] ω ≤ planarVisitCoefficient r/((t-s:ℝ≥0):ℝ) :=
    he.mono fun ω hω => hω.trans_le (planar_transition_ball_upper r _ (tsub_pos_of_lt hst))
  rw [← hset,← setIntegral_condExp (F.le s) hY hE]
  have hle := integral_mono_ae (integrable_condExp.restrict (s := E)) (integrable_const _)
    (ae_restrict_of_ae hbd)
  simpa only [setIntegral_const,smul_eq_mul,NNReal.coe_sub hst.le] using hle

private theorem planar_original_ball_lower (hB : IsFrenchSourceBrownian 2 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω=0) {r : ℝ} (hr : 0<r) (q : ℝ) (hq : q<1) :
    ∀ᶠ n : ℕ in atTop, q*planarVisitCoefficient r/(n+1:ℝ) ≤
      P.real (B ((n+1:ℕ):ℝ≥0) ⁻¹' planarVisitBall r) := by
  have hdiv : Tendsto (fun n : ℕ => -r^2/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp hdiv
  rw [Real.exp_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hq)] with n hn
  let t := ((n+1:ℕ):ℝ≥0)
  have ht : 0<t := by dsimp [t];positivity
  have hL : HasLaw (B t) (sourceBrownianGaussian 2 t) P :=
    (by simpa using hB.increment_law 0 t zero_le : HasLaw (fun ω => B t ω-B 0 ω) (sourceBrownianGaussian 2 t) P).congr
      (h0.mono fun ω hz => by simp [hz])
  have he : P.real (B t ⁻¹' planarVisitBall r) = sourceBrownianHeatAverage t
      ((planarVisitBall r).indicator 1) 0 := by
    change P.real {ω | B t ω ∈ planarVisitBall r} = _
    apply (hL.measureReal_eq (p := fun z => z ∈ planarVisitBall r) (show MeasurableSet (planarVisitBall r) from measurableSet_ball)).trans
    simp only [sourceBrownianHeatAverage,zero_add,integral_indicator_one (show MeasurableSet (planarVisitBall r) from measurableSet_ball)]
    rfl
  change _ ≤ P.real (B t ⁻¹' planarVisitBall r)
  rw [he]
  apply le_trans _ (planar_zero_ball_lower hr ht)
  have hh (a : ℝ) : a/(t:ℝ)=a/((n:ℝ)+1) := by simp [t]
  rw [hh,hh]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn.le (planarVisitCoefficient_pos hr).le) (by positivity)

private theorem planar_hit_ball_after_integer_cutoff (hB : IsFrenchSourceBrownian 2 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω=0) {r : ℝ} (hr : 0<r) (M : ℕ) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, M≤n ∧ B ((n+1:ℕ):ℝ≥0) ω ∈ planarVisitBall r := by
  let A := fun n : ℕ => B ((n+1:ℕ):ℝ≥0) ⁻¹' planarVisitBall r
  let F := Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable)
  have hA (n : ℕ) : MeasurableSet[F ((n+1:ℕ):ℝ≥0)] (A n) :=
    measurableSet_ball.preimage ((Filtration.stronglyAdapted_natural (fun t => (hB.measurable t).stronglyMeasurable) ((n+1:ℕ):ℝ≥0)).measurable)
  have hA' (n : ℕ) : MeasurableSet (A n) := F.le _ _ (hA n)
  have hit := planar_certain_visit_after_cutoff P A hA' (planarVisitCoefficient r) (planarVisitCoefficient_pos hr)
    (fun q _ => planar_original_ball_lower hB h0 hr q) (fun M k j => by
      let S := fun n : ℕ => A (M+n)
      let s : ℝ≥0 := (M+k+1 : ℕ)
      let t : ℝ≥0 := (M+(k+(j+1))+1 : ℕ)
      have hst : s<t := by dsimp [s,t];exact_mod_cast (by omega : M+k+1<M+(k+(j+1))+1)
      have hE : MeasurableSet[F s] (disjointed S k) := by
        rw [disjointed_eq_inter_compl]
        apply (hA (M+k)).inter
        apply MeasurableSet.iInter
        intro i
        apply MeasurableSet.iInter
        intro hi
        have hi' : (((M+i+1:ℕ):ℝ≥0)) ≤ s := by dsimp [s];exact_mod_cast (by omega : M+i+1≤M+k+1)
        exact ((F.mono hi') _ (hA (M+i))).compl
      have h := planar_past_ball_upper hB r hst hE
      change P.real (disjointed S k ∩ B t ⁻¹' planarVisitBall r) ≤ _
      apply h.trans_eq
      congr 2
      dsimp [s,t]
      push_cast
      ring) M
  have hae : (⋃ n, A (M+n)) ∈ ae P := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion (fun n => hA' (M+n)))).mpr
    (by rw [←ofReal_measureReal (μ := P) (measure_ne_top _ _),hit,ENNReal.ofReal_one])
  have hae' : ∀ᵐ ω ∂P, ω ∈ ⋃ n, A (M+n) := hae
  exact hae'.mono fun ω hw => by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    exact ⟨M+n,Nat.le_add_right _ _,hn⟩

theorem source_brownian_planar_neighborhood_recurrence (hB : IsEnglishSourceBrownian 2 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    ∀ᵐ ω ∂P, ∀ U ∈ 𝓝 (0 : Fin 2 → ℝ), ∃ᶠ t : ℝ≥0 in atTop, B t ω ∈ U := by
  have hf := hB.isFrench_of_deterministic_initial 0 h0
  have hall (m M : ℕ) := planar_hit_ball_after_integer_cutoff hf h0 (r := 1/(m+1:ℝ)) (by positivity) M
  filter_upwards [ae_all_iff.mpr (fun m => ae_all_iff.mpr (hall m))] with ω hω
  intro U hU
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  apply frequently_atTop.mpr
  intro T
  obtain ⟨M,hM⟩ := exists_nat_ge T
  obtain ⟨n,hn,hb⟩ := hω m M
  refine ⟨(n+1:ℕ), hM.trans (by exact_mod_cast (by omega : M≤n+1)),he ((Metric.ball_subset_ball hm.le) hb)⟩

end ProSto.Brownian
