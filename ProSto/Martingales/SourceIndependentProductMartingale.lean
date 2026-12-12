import ProSto.Martingales.SimpleWalkIncrementFiltration
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-! The normalized product of independent nonnegative integrable variables,
with a common positive mean and no essential bound on the individual factors. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω]

def sourceIndependentProduct (X : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  x * ∏ j : Fin n, X j.val ω

private theorem product_measurable (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (x : ℝ) (n : ℕ) :
    Measurable (sourceIndependentProduct X x n) :=
  Measurable.const_mul (Finset.measurable_prod _ fun (j : Fin n) _ => hm j.val) x

theorem source_independent_product_martingale (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hI : ∀ n, Integrable (X n) P) (hn : ∀ n, 0 ≤ᵐ[P] X n)
    (x d : ℝ) (hx : 0 < x) (hd : 0 < d) (hmean : ∀ n, ∫ ω, X n ω ∂P = d) :
    let S := sourceIndependentProduct X x
    let M := fun n ω => S n ω / d^n
    let F := Filtration.natural S (fun n => (product_measurable X hm x n).stronglyMeasurable)
    (∀ ω, S 0 ω = x) ∧ (∀ n ω, S (n+1) ω = S n ω * X n ω) ∧
    (∀ n, Integrable (S n) P) ∧ (∀ᵐ ω ∂P, ∀ n, 0 ≤ M n ω) ∧
    (∀ n, P[X n | F n] =ᵐ[P] fun _ => d) ∧ Martingale M F P := by
  intro S M F
  have hS (n : ℕ) : S (n+1) = S n * X n := by
    funext ω
    simp [S,sourceIndependentProduct,Fin.prod_univ_castSucc,mul_assoc]
  have hA : StronglyAdapted F S := Filtration.stronglyAdapted_natural _
  let G := simpleWalkIncrementFiltration X hm
  have hSG (n : ℕ) : Measurable[G n] (S n) := by
    have hhist : Measurable[G n] (simpleWalkIncrementHistory X n) := by
      change Measurable[simpleWalkPastSigma _] _
      rw [simpleWalkPastSigma_eq_comap]; exact comap_measurable _
    exact Measurable.const_mul (Finset.measurable_prod _ (fun j _ => (measurable_pi_apply j).comp hhist)) x
  have hFG (n : ℕ) : F n ≤ G n := by
    apply iSup₂_le
    intro j hj
    exact ((hSG j).mono (G.mono hj) le_rfl).comap_le
  have hinde (n : ℕ) : Indep (MeasurableSpace.comap (X n) inferInstance) (F n) P := by
    have h := simpleWalkIncrement_independent_past P X hm hi n
    rw [← BorelSpace.measurable_eq] at h
    exact indep_of_indep_of_le h le_rfl (hFG n)
  have hfun (n : ℕ) : IndepFun (S n) (X n) P :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le (hinde n).symm (hA n).measurable.comap_le le_rfl)
  have hint (n : ℕ) : Integrable (S n) P := by
    induction n with
    | zero => change Integrable (fun ω => x * ∏ j : Fin 0, X j.val ω) P
              simpa only [Finset.prod_empty,Finset.univ_eq_empty,mul_one] using (integrable_const x (μ := P))
    | succ n ih => rw [hS]; exact (hfun n).integrable_mul ih (hI n)
  have hc (n : ℕ) : P[X n | F n] =ᵐ[P] fun _ => d := by
    rw [←hmean n]
    exact condExp_indep_eq (hm n).comap_le (F.le n) (comap_measurable (X n)).stronglyMeasurable (hinde n)
  refine ⟨fun _ => by simp [S,sourceIndependentProduct], fun n ω => congrFun (hS n) ω,hint,?_,hc,?_⟩
  · filter_upwards [ae_all_iff.mpr hn] with ω hω n
    exact div_nonneg (mul_nonneg hx.le (Finset.prod_nonneg fun j _ => hω j.val)) (pow_nonneg hd.le _)
  · have hM (n : ℕ) : Integrable (M n) P := (hint n).div_const _
    apply martingale_nat (fun n => ((hA n).measurable.div_const _).stronglyMeasurable) hM
    intro n
    let C := fun ω => M n ω / d
    have heq : M (n+1) = C * X n := by
      funext ω
      change S (n+1) ω / d^(n+1) = (S n ω / d^n / d) * X n ω
      rw [hS]; simp [pow_succ,div_eq_mul_inv]; ring
    change M n =ᵐ[P] P[M (n+1) | F n]
    rw [heq]
    have hp := condExp_mul_of_stronglyMeasurable_left
      (show StronglyMeasurable[F n] C from (((hA n).measurable.div_const _).div_const _).stronglyMeasurable)
      (heq ▸ hM (n+1)) (hI n)
    filter_upwards [hp,hc n] with ω hpω hω
    rw [hpω]
    change M n ω = M n ω / d * P[X n | F n] ω
    rw [hω]; field_simp

end ProSto.Martingales
