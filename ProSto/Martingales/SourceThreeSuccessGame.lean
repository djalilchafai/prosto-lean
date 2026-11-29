import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Distributions.Bernoulli
import ProSto.Martingales.SimpleWalkIncrementFiltration

/-! The Bernoulli game and the first time that its last three tosses were successes.
Toss k in the Lean sequence is toss k+1 in the text. -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def successRun {Ω : Type*} (ξ : ℕ → Ω → ℝ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | n+1, ω => if ξ n ω = 1 then successRun ξ n ω + 1 else 0

def threeSuccessTime {Ω : Type*} (ξ : ℕ → Ω → ℝ) : Ω → WithTop ℕ :=
  hittingAfter (successRun ξ) (Ici 3) 0

def threeSuccessCapital {Ω : Type*} (ξ : ℕ → Ω → ℝ) (p : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, ω => (threeSuccessCapital ξ p n ω+1)*(ξ n ω/p)

theorem threeSuccess_run_ge_three {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    3 ≤ successRun ξ n ω ↔ 3 ≤ n ∧ ξ (n-3) ω=1 ∧ ξ (n-2) ω=1 ∧ ξ (n-1) ω=1 := by
  match n with
  | 0 => simp [successRun]
  | 1 => by_cases h : ξ 0 ω = 1 <;> simp [successRun,h]
  | 2 =>
    by_cases h : ξ 0 ω=1 <;> by_cases g : ξ 1 ω=1 <;> simp [successRun,h,g]
  | n+3 =>
    by_cases a : ξ n ω=1 <;> by_cases b : ξ (n+1) ω=1 <;> by_cases c : ξ (n+2) ω=1 <;>
      simp [successRun,a,b,c]

theorem successGame_toss_measurable_at {Ω : Type*} [m : MeasurableSpace Ω] (ξ : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ξ k)) (n k : ℕ) (hk : k < n) :
    Measurable[simpleWalkIncrementFiltration ξ hm n] (ξ k) := by
  change Measurable[simpleWalkPastSigma (simpleWalkIncrementHistory ξ n)] (ξ k)
  rw [simpleWalkPastSigma_eq_comap]
  exact (measurable_pi_apply (X := fun _ : Fin n => ℝ) (⟨k,hk⟩ : Fin n)).comp (comap_measurable _)

theorem three_success_game_first_time {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k))
    (hi : iIndepFun ξ P) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hl : ∀ k, HasLaw (ξ k) (bernoulliMeasure 1 0 p) P) :
    let T := threeSuccessTime ξ
    let U := threeSuccessCapital ξ p
    iIndepFun ξ P ∧ (∀ k, P.real {ω | ξ k ω=1}=p ∧ P.real {ω | ξ k ω=0}=1-p) ∧
    0 < (p : ℝ) ∧ (p : ℝ) ≤ 1 ∧ IsStoppingTime (simpleWalkIncrementFiltration ξ hm) T ∧
    (∀ n : ℕ, ∀ ω, T ω ≤ n ↔ ∃ j ≤ n, 3 ≤ j ∧ ξ (j-3) ω=1 ∧ ξ (j-2) ω=1 ∧ ξ (j-1) ω=1) ∧
    (∀ ω, T ω = 3 ↔ ξ 0 ω=1 ∧ ξ 1 ω=1 ∧ ξ 2 ω=1) ∧
    (∀ ω, U 0 ω=0) ∧ (∀ n ω, U (n+1) ω=(U n ω+1)*(ξ n ω/(p:ℝ))) := by
  intro T U
  let F := simpleWalkIncrementFiltration ξ hm
  have hR : Adapted F (successRun ξ) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact Measurable.ite (measurableSet_eq_fun (successGame_toss_measurable_at ξ hm _ n (Nat.lt_succ_self n)) measurable_const)
        ((ih.mono (F.mono n.le_succ) le_rfl).add measurable_const) measurable_const
  have hle (n : ℕ) (ω : Ω) : T ω ≤ n ↔ ∃ j ≤ n, 3 ≤ j ∧ ξ (j-3) ω=1 ∧ ξ (j-2) ω=1 ∧ ξ (j-1) ω=1 := by
    change hittingAfter _ _ 0 ω ≤ _ ↔ _
    rw [Nat.cast_withTop,hittingAfter_le_iff]
    simp only [mem_Icc,Nat.zero_le,true_and,mem_Ici,threeSuccess_run_ge_three]
  refine ⟨hi,fun k => ?_,hp,p.prop.2,hR.isStoppingTime_hittingAfter measurableSet_Ici,hle,?_,fun _ => rfl,fun _ _ => rfl⟩
  · have h (v : ℝ) : P.real {ω | ξ k ω=v}=(bernoulliMeasure (1:ℝ) 0 p).real {v} := by
      rw [←(hl k).map_eq, map_measureReal_apply (hm k) (measurableSet_singleton _)]
      rfl
    rw [h 1,h 0]
    simp
  · intro ω
    have hh : (3:WithTop ℕ) ≤ T ω := by
      by_contra! hlt
      obtain ⟨j,hj,hj'⟩ := hittingAfter_lt_iff.mp hlt
      have hg := ((threeSuccess_run_ge_three ξ j ω).mp hj').1
      exact (not_le.mpr hj.2) hg
    constructor
    · intro he
      obtain ⟨j,hj,hhj,ha,hb,hc⟩ := (hle 3 ω).mp he.le
      obtain rfl : j=3 := le_antisymm hj hhj
      exact ⟨ha,hb,hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact le_antisymm ((hle 3 ω).mpr ⟨3,le_rfl,le_rfl,ha,hb,hc⟩) hh

end ProSto.Martingales
