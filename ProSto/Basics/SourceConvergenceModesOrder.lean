import ProSto.Basics.ConvergenceRelationsFull
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.PSeries

/-! The partial order of the four convergence modes in `ch-rappels.tex`, lines 294–295. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace ProSto.Basics

private noncomputable def rareProbability (n : ℕ) : unitInterval :=
  ⟨1 / (n : ℝ), by positivity, by
    cases n with
    | zero => norm_num
    | succ n => exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos n)⟩

/-- Independent rare unit spikes converge in every positive finite mean order,
while almost every trajectory hits height one infinitely often. -/
theorem convergence_modes_mean_without_ae :
    ∃ (P : Measure (ℕ → ℕ)) (X : ℕ → (ℕ → ℕ) → ℝ), IsProbabilityMeasure P ∧
      (∀ n, Measurable (X n)) ∧ (∀ n p, MemLp (X n) p P) ∧
      (∀ p : ℝ, 0 < p → SourceMeanOrderConverges P X 0 p) ∧
      (∀ᵐ ω ∂P, ¬ Tendsto (fun n => X n ω) atTop (𝓝 0)) := by
  let μ := fun n => bernoulliMeasure (1:ℕ) 0 (rareProbability n)
  let P := Measure.infinitePi μ
  let S := fun n : ℕ => (fun ω : ℕ → ℕ => ω n) ⁻¹' {1}
  let X := fun n => (S n).indicator (fun _ => (1:ℝ))
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_singleton (1:ℕ)).preimage (measurable_pi_apply n)
  have hmass (n : ℕ) : P (S n) = ENNReal.ofReal (1/(n:ℝ)) := by
    rw [(measurePreserving_eval_infinitePi μ n).measure_preimage
      (measurableSet_singleton (1:ℕ)).nullMeasurableSet]
    exact (bernoulliMeasure_apply_of_mem_of_notMem (rareProbability n)
      (measurableSet_singleton (1:ℕ)) (by simp) (by simp : (0:ℕ) ∉ {1})).trans (by
        rw [← ENNReal.ofReal_coe_nnreal]
        rfl)
  have hi : iIndepFun (fun n (ω : ℕ → ℕ) => ω n) P :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have hs : iIndepSet S P := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro s
    exact hi.measure_inter_preimage_eq_mul s (sets := fun _ => {1})
      (fun _ _ => measurableSet_singleton _)
  have hsum : (∑' n, P (S n)) = ∞ := by
    by_contra h
    apply Real.not_summable_one_div_natCast
    have hreal (n : ℕ) : (P (S n)).toReal = 1/(n:ℝ) := by
      rw [hmass,ENNReal.toReal_ofReal (by positivity)]
    simpa only [hreal] using
      ENNReal.summable_toReal h
  have he := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
    (measure_limsup_eq_one hm hs hsum)
  refine ⟨P,X,inferInstance,fun n => measurable_const.indicator (hm n),
    fun n _ => (memLp_const _).indicator (hm n).nullMeasurableSet,?_,?_⟩
  · intro p hp
    have heq (n : ℕ) : (∫⁻ ω, (‖X n ω - (0 : (ℕ → ℕ) → ℝ) ω‖₊ : ℝ≥0∞)^p ∂P) = P (S n) := by
      have hfn : (fun ω => (‖X n ω - (0 : (ℕ → ℕ) → ℝ) ω‖₊ : ℝ≥0∞)^p) =
          (S n).indicator (fun _ => (1:ℝ≥0∞)) := by
        funext ω
        by_cases hw : ω ∈ S n <;> simp [X,hw,ENNReal.zero_rpow_of_pos hp]
      rw [hfn,lintegral_indicator_const (hm n),one_mul]
    unfold SourceMeanOrderConverges
    simp only [heq,hmass]
    have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1/p)] using
      (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp h0
  · filter_upwards [he] with ω hω
    intro ht
    obtain ⟨n,hn,hn'⟩ := ((mem_limsup_iff_frequently_mem.mp hω).and_eventually
      (ht.eventually_lt_const zero_lt_one)).exists
    simp [X,hn] at hn'

/-- On a uniform unit interval the spikes of height n+1 and width 1/(n+1)
converge pointwise to zero but their first absolute moment stays equal to one. -/
theorem convergence_modes_ae_without_mean :
    ∃ (P : Measure ℝ) (X : ℕ → ℝ → ℝ), IsProbabilityMeasure P ∧
      (∀ n, Measurable (X n)) ∧ (∀ n p, MemLp (X n) p P) ∧
      (∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 0)) ∧
      (∀ p : ℝ, 1 ≤ p → ¬ SourceMeanOrderConverges P X 0 p) := by
  let P : Measure ℝ := volume.restrict (Ioc 0 1)
  let a := fun n : ℕ => (n:ℝ)+1
  let S := fun n => Ioc 0 (1/(a n))
  let X := fun n => (S n).indicator (fun _ => a n)
  let : IsProbabilityMeasure P := ⟨by simp [P,Real.volume_Ioc]⟩
  have hm (n : ℕ) : Measurable (X n) := measurable_const.indicator measurableSet_Ioc
  refine ⟨P,X,inferInstance,hm,fun _ _ => (memLp_const _).indicator measurableSet_Ioc.nullMeasurableSet,?_,?_⟩
  · intro x
    apply Tendsto.congr' (f₁ := fun _ => 0) _ tendsto_const_nhds
    by_cases hx : 0 < x
    · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hx)] with n hn
      exact (indicator_of_notMem (fun h => hn.not_ge h.2 : x ∉ S n) _).symm
    · exact Eventually.of_forall fun n => (indicator_of_notMem (fun h => hx h.1 : x ∉ S n) _).symm
  · intro p hp h
    have h1 := (convergence_relations_independent P X 0 hm measurable_zero (le_refl (1:ℝ)) hp).1 h
    have hmoment (n : ℕ) : (∫⁻ ω, (‖X n ω‖₊ : ℝ≥0∞) ∂P) = 1 := by
      have ha : 1 ≤ a n := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha' : 0 < a n := zero_lt_one.trans_le ha
      have hsub : S n ⊆ Ioc 0 1 := fun _ hx =>
        ⟨hx.1,hx.2.trans ((div_le_one ha').mpr ha)⟩
      have hmass : P (S n) = ENNReal.ofReal (1/a n) := by
        rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub,Real.volume_Ioc,sub_zero]
      have hfn : (fun ω => (‖X n ω‖₊ : ℝ≥0∞)) =
          (S n).indicator (fun _ => ENNReal.ofReal (a n)) := by
        funext ω
        by_cases hw : ω ∈ S n
        · simp only [X,indicator_of_mem hw]
          change ‖a n‖ₑ = _
          rw [← ofReal_norm,Real.norm_eq_abs,abs_of_pos ha']
        · simp [X,hw]
      rw [hfn,lintegral_indicator_const measurableSet_Ioc,hmass, ← ENNReal.ofReal_mul ha'.le]
      simp [ha'.ne']
    simp [SourceMeanOrderConverges,hmoment] at h1

/-- A constant sequence of fair Bernoulli observations has the same law as its
complement but stays at distance one from that specified limit. -/
theorem convergence_modes_law_without_probability :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P) (X Y : Fin 2 → ℝ),
      Measurable X ∧ Measurable Y ∧
      TendstoInDistribution (fun _ : ℕ => X) atTop Y (fun _ => P) P ∧
      ¬ SourceProbabilityConverges P (fun _ => X) Y := by
  let half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  let P := bernoulliMeasure (0 : Fin 2) 1 half
  let X := fun i : Fin 2 => if i=0 then (1:ℝ) else 0
  let Y := fun i : Fin 2 => if i=0 then (0:ℝ) else 1
  have hx : Measurable X := Measurable.of_discrete
  have hy : Measurable Y := Measurable.of_discrete
  have hhalf : unitInterval.symm half = half := by
    apply Subtype.ext
    norm_num [unitInterval.coe_symm_eq,half]
  have hlaw : P.map X = P.map Y := by
    simp only [P,map_bernoulliMeasure' _ _ hx,map_bernoulliMeasure' _ _ hy]
    simp [X,Y,bernoulliMeasure_def,hhalf,add_comm]
  refine ⟨P,inferInstance,X,Y,hx,hy,?_,?_⟩
  · exact tendstoInDistribution_of_identDistrib 0 (fun _ => IdentDistrib.refl hx.aemeasurable)
      ⟨hx.aemeasurable,hy.aemeasurable,hlaw⟩
  · intro h
    have hs : {i | (1:ℝ) ≤ |X i - Y i|} = univ := by
      ext i
      by_cases hi : i=0 <;> simp [X,Y,hi]
    have ht := h 1 zero_lt_one
    simp only [hs,probReal_univ] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end ProSto.Basics
