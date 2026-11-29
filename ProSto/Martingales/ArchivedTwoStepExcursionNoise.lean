import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.PSeries

/-! Concrete centered coordinate noise for the archived two-step excursion example. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ProSto.Martingales

private noncomputable def excursionRate (j : ℕ) : unitInterval :=
  if j%2=0 then
    ⟨1/((j/2:ℕ):ℝ),by positivity,by
      generalize j/2 = k
      cases k with
      | zero => norm_num
      | succ k => exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos k)⟩
  else
    ⟨(1/2:ℝ)^(j/2),by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem excursionRate_even (k : ℕ) : (excursionRate (2*k) : ℝ) = 1/(k:ℝ) := by
  simp [excursionRate]
private theorem excursionRate_odd (k : ℕ) : (excursionRate (2*k+1) : ℝ) = (1/2:ℝ)^k := by
  simp [excursionRate,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]

/-- Independent centered increments. The bounded even increment is a rare
Bernoulli observation centered by 1/k. These hits occur infinitely often almost
surely. The compensating odd increment is eventually −1 almost surely. -/
theorem archived_excursion_noise_exists :
    ∃ (P : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure P) (D : ℕ → (ℕ → Fin 2) → ℝ)
      (A : ℕ → Set (ℕ → Fin 2)), (∀ j, Measurable (D j)) ∧ iIndepFun D P ∧
      (∀ j, Integrable (D j) P) ∧ (∀ j, (∫ ω, D j ω ∂P) = 0) ∧
      (∀ k ω, ‖D (2*k) ω‖ ≤ 1) ∧ (∀ k, MeasurableSet (A k)) ∧
      (∀ k, P.real (A k) = 1/(k:ℝ)) ∧
      (∀ k ω, D (2*k) ω = (A k).indicator (fun _ => (1:ℝ)) ω - 1/(k:ℝ)) ∧
      (∀ᵐ ω ∂P, ∃ᶠ k in atTop, ω ∈ A k) ∧
      (∀ᵐ ω ∂P, ∀ᶠ k in atTop, D (2*k+1) ω = -1) := by
  classical
  let μ := fun j => bernoulliMeasure (0:Fin 2) 1 (excursionRate j)
  let P := Measure.infinitePi μ
  let f := fun j (x : Fin 2) =>
    if j%2=0 then (if x=0 then (1:ℝ) else 0) - (excursionRate j : ℝ)
    else (if x=0 then (1:ℝ) else 0) / (excursionRate j : ℝ) - 1
  let D := fun j (ω : ℕ → Fin 2) => f j (ω j)
  let A := fun j => (fun ω : ℕ → Fin 2 => ω j) ⁻¹' {0}
  have hm j : Measurable (D j) := (measurable_of_countable (f j)).comp (measurable_pi_apply j)
  have hi : iIndepFun D P := iIndepFun_infinitePi (P := μ) (X := f) (fun j => measurable_of_countable (f j))
  have hl j : HasLaw (fun ω : ℕ → Fin 2 => ω j) (μ j) P := (measurePreserving_eval_infinitePi μ j).hasLaw
  have hI j : Integrable (D j) P := (hl j).integrable_comp (integrable_bernoulliMeasure _ _ _ (f j))
  have hmean j : (∫ ω, D j ω ∂P) = 0 := by
    change (∫ ω, (f j ∘ (fun ω => ω j)) ω ∂P) = 0
    rw [(hl j).integral_comp (measurable_of_countable (f j)).aestronglyMeasurable,
      show μ j = _ from rfl,integral_bernoulliMeasure]
    by_cases he : j%2=0
    · simp [f,he,smul_eq_mul]; ring
    · have hpos : 0 < (excursionRate j:ℝ) := by simp only [excursionRate,ite_eq_right he]; positivity
      simp [f,he,smul_eq_mul]
      field_simp
      ring
  have hA j : MeasurableSet (A j) := (measurableSet_singleton _).preimage (measurable_pi_apply j)
  have hmass j : P (A j) = ENNReal.ofReal (excursionRate j:ℝ) := by
    have h : P (A j) = μ j {0} := (hl j).measure_eq (measurableSet_singleton _)
    rw [h,show μ j = _ from rfl,bernoulliMeasure_apply_of_mem_of_notMem (x := (0:Fin 2)) (y := 1) _
      (measurableSet_singleton (0:Fin 2)) (mem_singleton _) (by decide : (1:Fin 2) ∉ ({0} : Set (Fin 2))),
      ← ENNReal.ofReal_coe_nnreal]
    rfl
  have hval k ω : D (2*k) ω = (A (2*k)).indicator (fun _ => (1:ℝ)) ω - 1/(k:ℝ) := by
    by_cases hw : ω ∈ A (2*k)
    · have h := (show ω (2*k)=0 from hw)
      simp [D,f,excursionRate_even,hw,h]
    · have h : ω (2*k) ≠ 0 := hw
      simp [D,f,excursionRate_even,hw,h]
  have hbounded k ω : ‖D (2*k) ω‖ ≤ 1 := by
    rw [hval,Real.norm_eq_abs]
    have hmin := (excursionRate (2*k)).2.1
    have hmax := (excursionRate (2*k)).2.2
    change 0 ≤ (excursionRate (2*k):ℝ) at hmin
    change (excursionRate (2*k):ℝ) ≤ 1 at hmax
    rw [excursionRate_even] at hmin hmax
    by_cases hw : ω ∈ A (2*k)
    · rw [indicator_of_mem hw]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [indicator_of_notMem hw]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hreal k : P.real (A (2*k)) = 1/(k:ℝ) := by
    rw [measureReal_def,hmass,excursionRate_even,ENNReal.toReal_ofReal (by positivity)]
  have hind : iIndepFun (fun j (ω : ℕ → Fin 2) => ω j) P :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have hsub := hind.precomp (g := fun k : ℕ => 2*k) (by intro a b h; change 2*a=2*b at h; omega)
  have hAi : iIndepSet (fun k => A (2*k)) P := (iIndepSet_iff_meas_biInter (fun k => hA (2*k))).mpr
    fun s => hsub.measure_inter_preimage_eq_mul s (sets := fun _ => {0}) (fun _ _ => measurableSet_singleton _)
  have hInf : (∑' k, P (A (2*k))) = ∞ := by
    by_contra h
    apply Real.not_summable_one_div_natCast
    simpa only [← measureReal_def,hreal] using ENNReal.summable_toReal h
  have hlim : ∀ᵐ ω ∂P, ω ∈ limsup (fun k => A (2*k)) atTop := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup (fun k => hA (2*k)))).mpr
    (measure_limsup_eq_one (fun k => hA (2*k)) hAi hInf)
  have hge : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_norm_lt_one (by norm_num)
  have hFin : (∑' k, P (A (2*k+1))) ≠ ∞ := by
    simpa only [hmass,excursionRate_odd] using hge.tsum_ofReal_ne_top
  refine ⟨P,inferInstance,D,fun k => A (2*k),hm,hi,hI,hmean,hbounded,fun k => hA _,hreal,hval,
    hlim.mono fun _ hw => mem_limsup_iff_frequently_mem.mp hw,?_⟩
  filter_upwards [ae_eventually_notMem hFin] with ω hw
  filter_upwards [hw] with k hk
  have hh : ω (2*k+1) ≠ 0 := hk
  simp [D,f,hh,show (2*k+1)%2=1 by omega]

end ProSto.Martingales
