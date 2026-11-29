import ProSto.Martingales.SimpleWalkNaturalFiltration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Martingale.Basic

/-! The compensated squared sum on the actual raw natural filtration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace ProSto.Martingales

theorem source_independent_square_sum_martingale {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P) (h2 : ∀ n, MemLp (X n) 2 P)
    (d σ : ℝ) (hmean : ∀ n, ∫ ω, X n ω ∂P = d) (hvar : ∀ n, Var[X n; P] = σ^2) :
    let S := simpleWalkPath X
    let Z := fun n ω => S n ω - (n:ℝ)*d
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable X hm n).stronglyMeasurable)
    Martingale (fun n ω => (Z n ω)^2 - (n:ℝ)*σ^2) F P := by
  intro S Z F
  let Y := fun n ω => X n ω - d
  let M := fun n ω => (Z n ω)^2 - (n:ℝ)*σ^2
  have hA : StronglyAdapted F S := Filtration.stronglyAdapted_natural _
  have hZ : StronglyAdapted F Z := fun n => (hA n).sub stronglyMeasurable_const
  have hZ2 (n) : MemLp (Z n) 2 P := (memLp_finsetSum (Finset.range n) (fun k _ => h2 k)).sub (memLp_const _)
  have hY2 (n) : MemLp (Y n) 2 P := (h2 n).sub (memLp_const d)
  have hF : F = simpleWalkIncrementFiltration X hm := simpleWalk_naturalFiltration_eq_incrementFiltration X hm
  have hc (n : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
      P[(fun ω => g (X n ω)) | F n] =ᵐ[P] fun _ => ∫ ω, g (X n ω) ∂P := by
    rw [hF]
    have h := simpleWalkIncrement_independent_past P X hm hi n
    rw [← BorelSpace.measurable_eq] at h
    exact condExp_indep_eq (hm n).comap_le (Filtration.le _ _) (hg.comp (comap_measurable _)).stronglyMeasurable h
  have hzero (n) : P[Y n | F n] =ᵐ[P] fun _ => 0 := by
    have h := hc n (fun z => z-d) (measurable_id.sub measurable_const)
    simpa only [Y,integral_sub ((h2 n).integrable one_le_two) (integrable_const _),hmean,
      integral_const,probReal_univ,one_smul,sub_self] using h
  have hsq (n) : P[(fun ω => (Y n ω)^2) | F n] =ᵐ[P] fun _ => σ^2 := by
    have hv := hvar n
    rw [variance_eq_integral (hm n).aemeasurable,hmean] at hv
    have h := hc n (fun z => (z-d)^2) ((measurable_id.sub measurable_const).pow_const 2)
    simpa only [Y,hv] using h
  have hstep (n : ℕ) (ω : Ω) : Z (n+1) ω = Z n ω + Y n ω := by
    simp only [Z,S,Y,simpleWalkPath,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    ring
  change Martingale M F P
  apply martingale_of_condExp_sub_eq_zero_nat (fun n => ((hZ n).pow 2).sub stronglyMeasurable_const)
    (fun n => ((hZ2 n).integrable_sq).sub (integrable_const _))
  intro n
  let H := fun ω => (2:ℝ)*Z n ω
  let V := fun ω => (Y n ω)^2
  have hov : Integrable (H * Y n) P := ((hZ2 n).const_mul 2).integrable_mul (hY2 n)
  have hv : Integrable V P := (hY2 n).integrable_sq
  have hdiff : M (n+1) - M n = H * Y n + V - (fun _ => σ^2) := by
    funext ω
    simp only [M,H,V,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,hstep,Nat.cast_add,Nat.cast_one]
    ring
  change P[M (n+1)-M n | F n] =ᵐ[P] 0
  rw [hdiff]
  have hp := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.mul (hZ n))
    hov ((hY2 n).integrable one_le_two)
  have ha := condExp_add hov hv (F n)
  have hs := condExp_sub (hov.add hv) (integrable_const (μ := P) (σ^2)) (F n)
  rw [condExp_of_stronglyMeasurable (F.le n) stronglyMeasurable_const (integrable_const _)] at hs
  filter_upwards [hp,ha,hs,hzero n,hsq n] with ω hpω haω hsω h₀ hσ
  change P[H * Y n | F n] ω = H ω * P[Y n | F n] ω at hpω
  change P[V | F n] ω = σ^2 at hσ
  change P[H * Y n + V - (fun _ => σ^2) | F n] ω = 0
  simp only [Pi.sub_apply,Pi.add_apply] at hsω haω
  rw [hsω,haω,hpω,h₀,hσ]; ring

end ProSto.Martingales
