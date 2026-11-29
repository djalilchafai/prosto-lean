import ProSto.Martingales.SourceIndependentSumMartingale
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Integration

/-! Wald's exponential on the raw natural filtration of the walk, derived
using only finiteness of the exponential moment at the stated parameter. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_wald_exponential (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hlaw : ∀ n, IdentDistrib (X n) (X 0) P P) (x α : ℝ)
    (hI : Integrable (fun ω => Real.exp (-α * X 0 ω)) P) :
    let S := fun n ω => simpleWalkPath X n ω + x
    let φ := Real.log (∫ ω, Real.exp (-α * X 0 ω) ∂P)
    let F := Filtration.natural S
      (fun n => ((simpleWalkPath_measurable X hm n).add measurable_const).stronglyMeasurable)
    Martingale (fun n ω => Real.exp (-α * S n ω - (n:ℝ)*φ)) F P := by
  intro S φ F
  let c := ∫ ω, Real.exp (-α * X 0 ω) ∂P
  have hpos : 0 < c := mgf_pos hI
  let g := fun z : ℝ => Real.exp (-α*z) / c
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hi0 : Integrable (fun ω => g (X 0 ω)) P := hI.div_const _
  have he0 : (∫ ω, g (X 0 ω) ∂P) = 1 := by
    simp only [g,integral_div,div_self hpos.ne',c]
  have hid (n : ℕ) := (hlaw n).comp hg
  let M := fun n ω => Real.exp (-α*S n ω - (n:ℝ)*φ)
  have hS : StronglyAdapted F S := Filtration.stronglyAdapted_natural _
  have hM : StronglyAdapted F M := fun n =>
    (((measurable_const.mul (hS n).measurable).sub measurable_const).exp).stronglyMeasurable
  have hstep (n : ℕ) : M (n+1) = M n * (g ∘ X n) := by
    funext ω
    have hs : S (n+1) ω = S n ω + X n ω := by simp [S,simpleWalkPath,Finset.sum_range_succ]; ring
    change Real.exp (-α*S (n+1) ω - (↑(n+1):ℝ)*φ) = Real.exp (-α*S n ω - (n:ℝ)*φ) * (Real.exp (-α*X n ω)/c)
    rw [hs,Nat.cast_add,Nat.cast_one,show -α*(S n ω+X n ω)-((n:ℝ)+1)*φ =
      (-α*S n ω-(n:ℝ)*φ)+(-α*X n ω-φ) by ring,Real.exp_add,Real.exp_sub (-α*X n ω) φ,show Real.exp φ = c from Real.exp_log hpos]
  have hF : F = simpleWalkIncrementFiltration X hm :=
    (source_natural_deterministic_shift (simpleWalkPath X) (simpleWalkPath_measurable X hm)
      (fun _ => x)).trans (simpleWalk_naturalFiltration_eq_incrementFiltration X hm)
  have hind (n : ℕ) : Indep (MeasurableSpace.comap (X n) inferInstance) (F n) P := by
    rw [hF]
    have h := simpleWalkIncrement_independent_past P X hm hi n
    rw [← BorelSpace.measurable_eq] at h
    exact h
  have hgX (n) : Measurable[MeasurableSpace.comap (X n) inferInstance] (g ∘ X n) := hg.comp (comap_measurable _)
  have hint (n : ℕ) : Integrable (M n) P := by
    induction n with
    | zero =>
      have h : M 0 = fun _ => Real.exp (-α*x) := by funext ω; simp [M,S,simpleWalkPath]
      rw [h]; exact integrable_const _
    | succ n ih =>
      have hpair : IndepFun (M n) (g ∘ X n) P :=
        (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le (hind n).symm (hM n).measurable.comap_le (hgX n).comap_le)
      rw [hstep]
      exact hpair.integrable_mul ih ((hid n).integrable_iff.mpr hi0)
  apply martingale_nat hM hint
  intro n
  have hc := condExp_indep_eq (hm n).comap_le (F.le n) (hgX n).stronglyMeasurable (hind n)
  have hc1 : P[g ∘ X n | F n] =ᵐ[P] fun _ => 1 := (hid n).integral_eq.trans he0 ▸ hc
  have hp := condExp_mul_of_stronglyMeasurable_left (hM n) (hstep n ▸ hint (n+1))
    ((hid n).integrable_iff.mpr hi0)
  rw [hstep]
  filter_upwards [hp,hc1] with ω hpω hω
  simpa [Pi.mul_apply,hω] using hpω.symm

/-- The biased two-point specialization, including p=q. -/
theorem source_wald_biased_rademacher (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (p q x : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p+q = 1)
    (hlaw : ∀ n, HasLaw (X n) (ENNReal.ofReal p • Measure.dirac (1:ℝ) +
      ENNReal.ofReal q • Measure.dirac (-1:ℝ)) P) :
    let S := fun n ω => simpleWalkPath X n ω + x
    let F := Filtration.natural S
      (fun n => ((simpleWalkPath_measurable X hm n).add measurable_const).stronglyMeasurable)
    Martingale (fun n ω => (q/p) ^ (S n ω)) F P := by
  let r := q/p
  have hr : 0 < r := div_pos hq hp
  let g := fun z : ℝ => Real.exp (Real.log r * z)
  have hg (z t : ℝ) : Integrable g (ENNReal.ofReal t • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hg₀ := (hlaw 0).integrable_comp ((hg 1 p).add_measure (hg (-1) q))
  have hmean : ∫ ω, g (X 0 ω) ∂P = 1 := by
    have he := (hlaw 0).integral_comp (f := g) (by dsimp [g]; fun_prop)
    rw [integral_add_measure (hg 1 p) (hg (-1) q),integral_smul_measure,integral_smul_measure] at he
    simp only [integral_dirac,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal hq.le,
      smul_eq_mul,g,mul_one,mul_neg_one,Real.exp_neg,Real.exp_log hr] at he
    calc
      _ = p*r + q*r⁻¹ := he
      _ = p+q := by dsimp [r]; field_simp; ring
      _ = 1 := hpq
  have h := source_wald_exponential P X hm hi (fun n => (hlaw n).identDistrib (hlaw 0)) x
    (-Real.log r) (by simpa only [neg_neg,g,Function.comp_def] using hg₀)
  dsimp only at h ⊢
  change Martingale (fun n ω => r ^ (simpleWalkPath X n ω + x)) _ P
  have hv : (∫ ω, Real.exp (Real.log r * X 0 ω) ∂P) = 1 := hmean
  simpa only [neg_neg,hv,Real.log_one,mul_zero,sub_zero,Real.rpow_def_of_pos hr] using h

end ProSto.Martingales
