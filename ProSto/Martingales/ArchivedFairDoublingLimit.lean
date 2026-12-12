import ProSto.Martingales.SourceIndependentProductMartingale
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli

/-! A genuine nonnegative martingale which converges almost surely to zero but
has constant first moment one, archived in `ch-martingales.tex` line 2000. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

theorem archived_fair_doubling_ae_not_L1 :
    ∃ (P : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure P) (F : Filtration ℕ inferInstance)
      (M : ℕ → (ℕ → Fin 2) → ℝ), Martingale M F P ∧
      (∀ n, Integrable (M n) P) ∧ (∀ᵐ ω ∂P, ∀ n, 0 ≤ M n ω) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, M n ω = 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 0)) ∧
      (∀ n, (∫ ω, M n ω ∂P) = 1) ∧
      ¬ Tendsto (fun n => lpNorm (M n - 0) 1 P) atTop (𝓝 0) := by
  let p : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  let μ := bernoulliMeasure (0:Fin 2) 1 p
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let g := fun i : Fin 2 => if i=0 then (0:ℝ) else 2
  let Y := fun n (ω : ℕ → Fin 2) => g (ω n)
  have hm n : Measurable (Y n) := (measurable_of_countable g).comp (measurable_pi_apply n)
  have hi : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => g) (fun _ => measurable_of_countable g)
  have hl n : HasLaw (fun ω : ℕ → Fin 2 => ω n) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).hasLaw
  have hI n : Integrable (Y n) P := (hl n).integrable_comp (integrable_bernoulliMeasure _ _ p g)
  have hmean n : (∫ ω, Y n ω ∂P) = 1 := by
    change (∫ ω, g ((fun ω : ℕ → Fin 2 => ω n) ω) ∂P) = 1
    have h := (hl n).integral_comp (f := g) (measurable_of_countable g).aestronglyMeasurable
    rw [show (fun ω : ℕ → Fin 2 => g (ω n)) = g ∘ (fun ω => ω n) from rfl,h]
    norm_num [μ,integral_bernoulliMeasure,g,p,unitInterval.coe_symm_eq]
  have hn n : 0 ≤ᵐ[P] Y n := ae_of_all P fun ω => by dsimp [Y,g]; split_ifs <;> norm_num
  let M := sourceIndependentProduct Y 1
  have hMm n : Measurable (M n) :=
    Measurable.const_mul (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun (j : Fin n) _ => hm j.val) 1
  let F := Filtration.natural M (fun n => (hMm n).stronglyMeasurable)
  obtain ⟨h0,hr,hiM,hnM,_,hmart⟩ := source_independent_product_martingale P Y hm hi hI hn 1 1
    zero_lt_one zero_lt_one hmean
  have hMF : Martingale M F P := by simpa only [one_pow,div_one] using hmart
  have hpos : ∀ᵐ ω ∂P, ∀ n, 0 ≤ M n ω := by simpa only [one_pow,div_one] using hnM
  let A := fun n => (fun ω : ℕ → Fin 2 => ω n) ⁻¹' {0}
  have hA n : MeasurableSet (A n) := (measurableSet_singleton (0 : Fin 2)).preimage (measurable_pi_apply n)
  have hprob n : P (A n) = ENNReal.ofReal (1/2) := by
    have h : P (A n) = μ {0} := (hl n).measure_eq (measurableSet_singleton _)
    rw [h,show μ = _ from rfl,bernoulliMeasure_apply_of_mem_of_notMem (x := (0:Fin 2)) (y := 1) p
      (measurableSet_singleton (0:Fin 2)) (mem_singleton _) (by decide : (1:Fin 2) ∉ ({0} : Set (Fin 2))),
      ← ENNReal.ofReal_coe_nnreal]
    rfl
  have hind : iIndepFun (fun n (ω : ℕ → Fin 2) => ω n) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) (fun _ => measurable_id)
  have hAi : iIndepSet A P := (iIndepSet_iff_meas_biInter hA).mpr fun s =>
    hind.measure_inter_preimage_eq_mul s (sets := fun _ => {0}) (fun _ _ => measurableSet_singleton _)
  have hsum : (∑' n, P (A n)) = ∞ := by
    simp only [hprob,ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num : ENNReal.ofReal (1/2) ≠ 0)]
  have he := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hA)).mpr
    (measure_limsup_eq_one hA hAi hsum)
  have hstop : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, M n ω = 0 := by
    filter_upwards [he] with ω hω
    obtain ⟨k,hk⟩ := (mem_limsup_iff_frequently_mem.mp hω).exists
    have hk' : ω k = 0 := hk
    filter_upwards [eventually_gt_atTop k] with n hn
    change 1 * ∏ j : Fin n, Y j.val ω = 0
    rw [one_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨k,hn⟩ : Fin n)) (by simp [Y,g,hk'])
  have hfirst n : (∫ ω, M n ω ∂P) = 1 := by
    have h := hMF.setIntegral_eq (Nat.zero_le n) (s := univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ,show M 0 = fun _ => 1 from funext h0,integral_const,
      probReal_univ,one_smul] using h.symm
  refine ⟨P,inferInstance,F,M,hMF,hiM,hpos,hstop,hstop.mono fun _ h => tendsto_const_nhds.congr' (h.mono fun _ hw => hw.symm),hfirst,?_⟩
  have hnorm (n : ℕ) : lpNorm (M n) 1 P = 1 := by
    rw [lpNorm_one_eq_integral_norm (show AEStronglyMeasurable (M n) P from (hiM n).aestronglyMeasurable)]
    simp only [Real.norm_eq_abs]
    exact (integral_congr_ae (hpos.mono fun ω hw => abs_of_nonneg (hw n))).trans (hfirst n)
  simp [hnorm]

end ProSto.Martingales
