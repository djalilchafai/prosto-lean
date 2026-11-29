import ProSto.Martingales.SourceThreeSuccessBlocks
import ProSto.Martingales.SourceIndependentSumMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The capital at and before the first triple and its fair centered martingale. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def successCapitalLevel (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (successCapitalLevel p n+1)/p

private theorem level_properties (p : unitInterval) (hp : 0 < (p : ℝ)) :
    (∀ n, 0 ≤ successCapitalLevel p n) ∧ Monotone (successCapitalLevel p) := by
  have h (n) : 0 ≤ successCapitalLevel p n := by
    induction n with
    | zero => rfl
    | succ n ih => exact div_nonneg (by linarith) hp.le
  refine ⟨h,monotone_nat_of_le_succ fun n => (le_div_iff₀ hp).mpr ?_⟩
  have hm := mul_le_mul_of_nonneg_left p.property.2 (h n)
  linarith

private theorem run_le_index {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    successRun ξ n ω ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold successRun; split <;> omega

private theorem capital_eq_run_level {Ω : Type*} (ξ : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω)
    (hb : ∀ n, ξ n ω=0 ∨ ξ n ω=1) (n : ℕ) :
    threeSuccessCapital ξ p n ω = successCapitalLevel p (successRun ξ n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases hb n with hn|hn <;> simp [threeSuccessCapital,successRun,hn,successCapitalLevel,ih,div_eq_mul_inv]

private theorem run_first_hit {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    (∀ n : ℕ, (n : WithTop ℕ)<threeSuccessTime ξ ω → successRun ξ n ω < 3) ∧
    (threeSuccessTime ξ ω≠⊤ → stoppedValue (successRun ξ) (threeSuccessTime ξ) ω=3) := by
  have hpre (n : ℕ) (hn : (n : WithTop ℕ)<threeSuccessTime ξ ω) : successRun ξ n ω < 3 :=
    lt_of_not_ge (fun hg => hn.not_ge (hittingAfter_le_of_mem (Nat.zero_le n) (show successRun ξ n ω ∈ Ici 3 from hg)))
  refine ⟨hpre,fun hf => ?_⟩
  have hhit := hittingAfter_mem_set_of_ne_top hf
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp hf
  change 3 ≤ successRun ξ (threeSuccessTime ξ ω).untopA ω at hhit
  change successRun ξ (threeSuccessTime ξ ω).untopA ω = 3
  rw [←hn] at hhit ⊢
  change 3 ≤ successRun ξ n ω at hhit
  change successRun ξ n ω = 3
  cases n with
  | zero => simp [successRun] at hhit
  | succ n =>
    have h := hpre n (hn ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))
    by_cases hlast : ξ n ω = 1 <;> simp [successRun,hlast] at hhit ⊢
    omega

theorem source_three_success_capital_martingale {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k))
    (hi : iIndepFun ξ P) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hl : ∀ k, HasLaw (ξ k) (bernoulliMeasure 1 0 p) P) :
    let U := threeSuccessCapital ξ p
    let M := fun n ω => U n ω - (n : ℝ)
    let F := simpleWalkIncrementFiltration ξ hm
    let T := threeSuccessTime ξ
    let u := (1/(p : ℝ))*(1+(1/(p : ℝ))*(1+1/(p : ℝ)))
    Martingale M F P ∧ (∀ ω, M 0 ω=0) ∧
      (∀ᵐ ω ∂P, stoppedValue U T ω=u ∧ (∀ n, 0 ≤ stoppedProcess U T n ω ∧ stoppedProcess U T n ω ≤ u) ∧
        (T ω=3 → U 3 ω=u) ∧ ∀ n : ℕ, (n : WithTop ℕ) < T ω →
          U n ω ∈ ({0,1/(p:ℝ),1/(p:ℝ)+1/(p:ℝ)^2} : Set ℝ)) := by
  intro U M F T u
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ξ n ω=0 ∨ ξ n ω=1 := by
    apply ((hl n).ae_iff (p:=fun z : ℝ => z=0 ∨ z=1) (by fun_prop)).mpr
    rw [ae_iff]
    apply bernoulliMeasure_apply_of_notMem_of_notMem
    · exact ((measurableSet_eq_fun measurable_id measurable_const).union (measurableSet_eq_fun measurable_id measurable_const)).compl
    all_goals simp
  have hIξ (n : ℕ) : Integrable (ξ n) P := (hl n).integrable_comp (integrable_bernoulliMeasure 1 0 p id)
  have hmean (n : ℕ) : ∫ ω, ξ n ω ∂P = (p : ℝ) := by rw [(hl n).integral_eq,integral_bernoulliMeasure]; simp
  have had : StronglyAdapted F U := by
    intro n
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n ih =>
      exact ((ih.mono (F.mono n.le_succ)).add stronglyMeasurable_const).mul
        ((successGame_toss_measurable_at ξ hm _ n n.lt_succ_self).div_const _).stronglyMeasurable
  have hI (n : ℕ) : Integrable (U n) P := by
    apply (integrable_const (successCapitalLevel p n)).mono' ((had n).mono (F.le n)).aestronglyMeasurable
    filter_upwards [ae_all_iff.mpr hb] with ω hw
    rw [show U n ω=_ from capital_eq_run_level ξ _ ω hw n,Real.norm_eq_abs,abs_of_nonneg ((level_properties p hp).1 _)]
    exact (level_properties p hp).2 (run_le_index ξ n ω)
  have hcondξ (n : ℕ) : P[ξ n | F n] =ᵐ[P] fun _ => (p : ℝ) := by
    have hind := simpleWalkIncrement_independent_past P ξ hm hi n
    rw [← BorelSpace.measurable_eq] at hind
    rw [←hmean n]
    exact condExp_indep_eq (hm n).comap_le (F.le n) (comap_measurable _).stronglyMeasurable hind
  have hcondU (n : ℕ) : P[U (n+1) | F n] =ᵐ[P] fun ω => U n ω+1 := by
    let V := fun ω => (U n ω + 1)/(p:ℝ)
    have he : U (n+1) = V * ξ n := by funext ω; change (U n ω+1)*(ξ n ω/(p:ℝ)) = (U n ω+1)/(p:ℝ)*ξ n ω; ring
    rw [he]
    have hv : StronglyMeasurable[F n] V := (((had n).measurable.add measurable_const).div_const _).stronglyMeasurable
    apply (condExp_mul_of_stronglyMeasurable_left hv (he ▸ hI (n+1)) (hIξ n)).trans
    filter_upwards [hcondξ n] with ω hω
    change V ω * P[ξ n | F n] ω = _
    rw [hω]; exact div_mul_cancel₀ _ hp.ne'
  have mart : Martingale M F P := by
    apply martingale_nat (fun n => (had n).sub stronglyMeasurable_const)
      (fun n => (hI n).sub (integrable_const (n:ℝ)))
    intro n
    have he := condExp_sub (hI (n+1)) (integrable_const (μ:=P) ((n+1:ℕ):ℝ)) (F n)
    rw [condExp_const (F.le n)] at he
    filter_upwards [he,hcondU n] with ω hω hξ
    change U n ω - n = _
    rw [hω]; simp [hξ]
  have hfin := (source_three_success_geometric_coupling P ξ hm hi p hp hl).2.1
  have h3 : successCapitalLevel p 3=u := by dsimp [successCapitalLevel,u]; ring
  refine ⟨mart,fun _ => by simp [M,U,threeSuccessCapital],?_⟩
  filter_upwards [ae_all_iff.mpr hb,hfin] with ω hw ht
  have eqlevel := capital_eq_run_level ξ (p:ℝ) ω hw
  have hrun := run_first_hit ξ ω
  have he : stoppedValue U T ω=u :=
    (eqlevel (T ω).untopA).trans ((congrArg (successCapitalLevel p) (hrun.2 ht.2.2)).trans h3)
  refine ⟨he,fun n => ?_,fun hh => by change U (T ω).untopA ω = u at he; rw [hh] at he; exact he,fun n hn => ?_⟩
  · by_cases hn : (n : WithTop ℕ)<T ω
    · rw [stoppedProcess_eq_of_le (u:=U) (i:=n) hn.le,show U n ω = _ from eqlevel n,←h3]
      exact ⟨(level_properties p hp).1 _,(level_properties p hp).2 (hrun.1 n hn).le⟩
    · rw [stoppedProcess_eq_of_ge (u:=U) (i:=n) (le_of_not_gt hn)]
      change 0 ≤ stoppedValue U T ω ∧ stoppedValue U T ω ≤ u
      rw [he,←h3]; exact ⟨(level_properties p hp).1 _,le_rfl⟩
  · have hsmall := hrun.1 n hn
    rw [show U n ω = _ from eqlevel n]
    interval_cases h : successRun ξ n ω <;>
      simp [successCapitalLevel,mem_insert_iff,mem_singleton_iff]
    right; right; ring

end ProSto.Martingales
