import ProSto.Martingales.SourceThreeSuccessCapital
import ProSto.Martingales.RandomStoppingSourceUniformIntegrability

/-! Optional stopping computes the original waiting-time expectation for 111. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem source_three_success_optional_stopping {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k))
    (hi : iIndepFun ξ P) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hl : ∀ k, HasLaw (ξ k) (bernoulliMeasure 1 0 p) P) :
    let T := threeSuccessTime ξ
    let U := threeSuccessCapital ξ p
    let M := fun n ω => U n ω - (n : ℝ)
    let F := simpleWalkIncrementFiltration ξ hm
    let u := (1/(p:ℝ))*(1+(1/(p:ℝ))*(1+1/(p:ℝ)))
    let L := fun ω => (((T ω).untopD 0 : ℕ) : ℝ)
    let K := fun ω => Gaussian.rejectionSamplerIndex ({fun _ : Fin 3 => (1 : ℝ)} : Set (Fin 3 → ℝ))
      (fun k j => ξ (3*k+j.val) ω)
    Martingale M F P ∧ IsStoppingTime F T ∧ (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧
      Integrable L P ∧ Integrable (fun ω => u + 3*((K ω+1:ℕ):ℝ)) P ∧
      (∀ᵐ ω ∂P, (∀ n, |stoppedProcess M T n ω| ≤ u+L ω) ∧ u+L ω ≤ u+3*((K ω+1:ℕ):ℝ)) ∧
      UniformIntegrable (stoppedProcess M T) 1 P ∧ (∀ᵐ ω ∂P, stoppedValue U T ω=u) ∧
      (∫ ω, L ω ∂P) = ∫ ω, stoppedValue U T ω ∂P ∧ (∫ ω, stoppedValue U T ω ∂P) = u ∧
      u=1/(p:ℝ)+1/(p:ℝ)^2+1/(p:ℝ)^3 ∧ u ≤ 3/(p:ℝ)^3 ∧
      3/(p:ℝ)^3 = 3*(∫ ω, ((K ω+1:ℕ):ℝ) ∂P) := by
  intro T U M F u L K
  have game := three_success_game_first_time P ξ hm hi p hp hl
  have hT : IsStoppingTime F T := game.2.2.2.2.1
  have cap := source_three_success_capital_martingale P ξ hm hi p hp hl
  have mart : Martingale M F P := cap.1
  have block := source_three_success_geometric_coupling P ξ hm hi p hp hl
  have hf : ∀ᵐ ω ∂P, T ω ≠ ⊤ := block.2.1.mono fun _ hw => hw.2.2
  have hK : Integrable (fun ω => ((K ω+1 : ℕ):ℝ)) P := block.2.2.2.1
  have hInt : Integrable (fun ω => 3*((K ω+1 : ℕ):ℝ)) P := hK.const_mul 3
  have hL : Measurable L := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    ((measurable_of_countable (WithTop.untopD 0)).comp (hT.measurable.mono hT.measurableSpace_le le_rfl))
  have ble : ∀ᵐ ω ∂P, L ω ≤ 3*((K ω+1:ℕ):ℝ) := by
    filter_upwards [block.2.1] with ω hw
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw.2.2
    change (t : WithTop ℕ) = T ω at ht
    have hh := hw.2.1
    change T ω ≤ ((3*(K ω+1):ℕ):WithTop ℕ) at hh
    rw [←ht] at hh
    have hn := WithTop.coe_le_coe.mp hh
    change (((T ω).untopD 0:ℕ):ℝ) ≤ _
    rw [←ht]
    change (t:ℝ) ≤ 3*((K ω+1:ℕ):ℝ)
    exact_mod_cast hn
  have hLI : Integrable L P := hInt.mono' hL.aestronglyMeasurable
    (ble.mono fun ω hω => by simpa [L] using hω)
  have bd : ∀ᵐ ω ∂P, ∀ n, |stoppedProcess M T n ω| ≤ u+L ω := by
    filter_upwards [cap.2.2,hf] with ω hw hfin n
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hU := hw.2.1 n
    change 0 ≤ stoppedProcess U T n ω ∧ stoppedProcess U T n ω ≤ u at hU
    rw [sourceStoppedProcess_of_finite_value U T n ω t ht.symm] at hU
    rw [sourceStoppedProcess_of_finite_value M T n ω t ht.symm]
    change |U (min n t) ω - (min n t:ℕ)| ≤ u+(((T ω).untopD 0:ℕ):ℝ)
    rw [←ht,WithTop.untopD_coe]
    change 0 ≤ U (min n t) ω ∧ U (min n t) ω ≤ u at hU
    have hmin : ((min n t : ℕ) : ℝ) ≤ t := by exact_mod_cast min_le_right n t
    have hnon : (0:ℝ) ≤ (min n t:ℕ) := by positivity
    exact abs_le.mpr ⟨by linarith [hU.1,hU.2],by linarith [hU.1,hU.2]⟩
  have hui := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess M T)
    (fun n => (integrable_stoppedProcess hT mart.integrable n).1) (fun ω => u+L ω)
    ((integrable_const _).add hLI) (fun n => bd.mono fun _ h => h n)
  have endU : stoppedValue U T =ᵐ[P] fun _ => u := cap.2.2.mono fun _ hw => hw.1
  have hUI : Integrable (stoppedValue U T) P := (integrable_const u).congr endU.symm
  have hUM : stoppedValue M T =ᵐ[P] stoppedValue U T - L := by
    filter_upwards [hf] with ω hw
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    change U (T ω).untopA ω - ((T ω).untopA:ℝ) = U (T ω).untopA ω-(((T ω).untopD 0:ℕ):ℝ)
    rw [←ht]; rfl
  have he := (((doobStopping_full_source_theorem P F M T hT).1 mart).2.2 (Or.inr (Or.inl ⟨hf,hui⟩))).2
  change (∫ ω, stoppedValue M T ω ∂P) = ∫ ω, M 0 ω ∂P at he
  rw [integral_congr_ae hUM,integral_sub' hUI hLI,show M 0 = 0 from funext cap.2.1] at he
  simp only [Pi.zero_apply,integral_zero] at he
  have huExp : (∫ ω, stoppedValue U T ω ∂P) = u := by rw [integral_congr_ae endU]; simp
  have hu : u=1/(p:ℝ)+1/(p:ℝ)^2+1/(p:ℝ)^3 := by dsimp [u]; ring
  refine ⟨mart,hT,hf,hLI,(integrable_const u).add hInt,bd.and (ble.mono fun ω h => by linarith),hui,endU,
    (sub_eq_zero.mp he).symm,huExp,hu,?_,?_⟩
  · rw [hu]
    apply (le_div_iff₀ (pow_pos hp 3)).mpr
    have hpp : (p:ℝ)^2 ≤ 1 := pow_le_one₀ p.prop.1 p.prop.2
    field_simp
    nlinarith [p.prop.2]
  · rw [block.2.2.2.2]; ring

end ProSto.Martingales
