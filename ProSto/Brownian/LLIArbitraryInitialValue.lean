import ProSto.Brownian.LLITimeInversion

/-! Centering the original independent Gaussian increments allows arbitrary
initial values, including random initial values. The initial value vanishes
under the large-time normalization. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem lli_center_isBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0→Ω→ℝ}
    (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    IsBrownianReal (fun t ω=>B t ω-B 0 ω) P := by
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw ?_ ?_, ?_⟩
  · intro t
    simpa only [tsub_zero] using hl 0 t zero_le
  · intro n u hu
    have he : (fun i : Fin n => fun ω =>
        (B (u i.succ) ω-B 0 ω)-(B (u i.castSucc) ω-B 0 ω)) =
        (fun i : Fin n => fun ω=>B (u i.succ) ω-B (u i.castSucc) ω) := by
      funext i ω
      ring
    rw [he]
    exact hi n u hu
  · filter_upwards [hc] with ω hω
    exact hω.sub continuous_const

theorem lli_large_time_scale_tendsto : Tendsto lliLargeTimeScale atTop atTop := by
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  exact Real.tendsto_sqrt_atTop.comp
    ((ht.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)))

theorem lli_lim_bounds_add_vanishing {T : Type*} (f : Filter T) [NeBot f]
    (u v : T→ℝ) (a b : ℝ)
    (hi : liminf (fun t=>(u t:EReal)) f = (a:EReal))
    (hs : limsup (fun t=>(u t:EReal)) f = (b:EReal))
    (hv : Tendsto v f (𝓝 0)) :
    liminf (fun t=>((u t+v t:ℝ):EReal)) f = (a:EReal) ∧
    limsup (fun t=>((u t+v t:ℝ):EReal)) f = (b:EReal) := by
  have hvE : Tendsto (fun t=>(v t:EReal)) f (𝓝 (0:EReal)) :=
    EReal.tendsto_coe.mpr hv
  have hvi := hvE.liminf_eq
  have hvs := hvE.limsup_eq
  have hup := EReal.limsup_add_le (u:=fun t=>(u t:EReal)) (v:=fun t=>(v t:EReal))
    (f:=f) (Or.inr (by rw [hvs]; simp)) (Or.inr (by rw [hvs]; simp))
  have hlo := EReal.le_limsup_add (u:=fun t=>(u t:EReal)) (v:=fun t=>(v t:EReal)) (f:=f)
  have hil := EReal.le_liminf_add (u:=fun t=>(u t:EReal)) (v:=fun t=>(v t:EReal)) (f:=f)
  have hiu := EReal.liminf_add_le (u:=fun t=>(v t:EReal)) (v:=fun t=>(u t:EReal))
    (f:=f) (Or.inl (by rw [hvs]; simp)) (Or.inl (by rw [hvs]; simp))
  simp only [hi,hs,hvi,hvs,zero_add,add_zero] at hup hlo hil hiu
  have he : (fun t=>((u t+v t:ℝ):EReal)) =
      (fun t=>(u t:EReal))+(fun t=>(v t:EReal)) := by
    funext t
    exact EReal.coe_add _ _
  rw [he]
  exact ⟨le_antisymm (by simpa only [add_comm] using hiu) hil,le_antisymm hup hlo⟩

/-- The literal four limits in LLIMB, retaining the source's arbitrary initial
value. The hypotheses are precisely continuous independent Gaussian increments
and measurable coordinates; no law or independence of the initial value is
required for this conclusion. -/
theorem lli_full_source {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    ∀ᵐ ω ∂P,
      liminf (fun t : ℝ≥0=>(((B t ω-B 0 ω)/lliSmallTimeScale t:ℝ):EReal))
        (𝓝[>] (0:ℝ≥0)) = -1 ∧
      limsup (fun t : ℝ≥0=>(((B t ω-B 0 ω)/lliSmallTimeScale t:ℝ):EReal))
        (𝓝[>] (0:ℝ≥0)) = 1 ∧
      liminf (fun t : ℝ≥0=>((B t ω/lliLargeTimeScale t:ℝ):EReal)) atTop = -1 ∧
      limsup (fun t : ℝ≥0=>((B t ω/lliLargeTimeScale t:ℝ):EReal)) atTop = 1 := by
  let C : ℝ≥0→Ω→ℝ := fun t ω=>B t ω-B 0 ω
  have hC : IsBrownianReal C P := lli_center_isBrownian hi hl hc
  have hmC : ∀t,Measurable (C t) := fun t=>(hm t).sub (hm 0)
  filter_upwards [lli_small_time_standard P C hC hmC,
    lli_large_time_standard P C hC hmC] with ω hsmall hlarge
  have hv : Tendsto (fun t=>B 0 ω/lliLargeTimeScale t) atTop (𝓝 0) :=
    lli_large_time_scale_tendsto.const_div_atTop _
  have hadd := lli_lim_bounds_add_vanishing atTop (fun t=>C t ω/lliLargeTimeScale t)
    (fun t=>B 0 ω/lliLargeTimeScale t) (-1) 1 hlarge.1 hlarge.2 hv
  have he : (fun t=>C t ω/lliLargeTimeScale t+B 0 ω/lliLargeTimeScale t) =
      (fun t=>B t ω/lliLargeTimeScale t) := by
    funext t
    dsimp [C]
    rw [←add_div]
    congr 1
    ring
  have heE := congrArg (fun f : ℝ≥0→ℝ => fun t=>(f t:EReal)) he
  rw [heE] at hadd
  exact ⟨hsmall.1,hsmall.2,hadd.1,hadd.2⟩
end ProSto.Brownian
