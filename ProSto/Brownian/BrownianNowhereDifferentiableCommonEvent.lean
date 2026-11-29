import ProSto.Brownian.BrownianNowhereDifferentiableBadGrid

/-! One common probability-one event BEFORE quantifying over possible times.
Only countable grid/horizon/slope events are used. No measurability of an
uncountable exceptional-time event, completeness, or event in F0 is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Brownian

lemma brownianNowhere_ae_not_eventually_of_probability_zero_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (hA : Tendsto (fun n => P.real (A n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ¬∀ᶠ n in atTop, ω∈A n := by
  let T : ℕ → Set Ω := fun N => ⋂ n≥N, A n
  have hT (N : ℕ) : P (T N)=0 := by
    have hb : ∀ᶠ n in atTop, P.real (T N)≤P.real (A n) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      apply measureReal_mono ?_ (measure_ne_top P (A n))
      intro ω hω
      have hω' : ∀ n≥N, ω∈A n := by simpa only [T,mem_iInter] using hω
      exact hω' n hn
    have hzR : P.real (T N)=0 := le_antisymm (ge_of_tendsto hA hb) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (P (T N))).mp hzR |>.resolve_right (measure_ne_top _ _)
  have hU : P (⋃ N, T N)=0 := measure_iUnion_null hT
  rw [ae_iff]
  simp only [not_not]
  have he : {ω | ∀ᶠ n in atTop, ω∈A n}=⋃ N, T N := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,T,mem_iInter,eventually_atTop]
  rwa [he]

lemma brownianNowhere_common_grid_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P) :
    ∀ᵐ ω ∂P, ∀ K C : ℕ, ¬∀ᶠ m in atTop, ω∈brownianNowhereBadGrid B K C m := by
  apply ae_all_iff.mpr
  intro K
  apply ae_all_iff.mpr
  intro C
  exact brownianNowhere_ae_not_eventually_of_probability_zero_limit P _
    (brownianNowhere_bad_grid_probability_tendsto_zero P B hi hl K C)

end ProSto.Brownian
