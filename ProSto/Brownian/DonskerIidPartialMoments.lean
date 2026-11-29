import ProSto.Brownian.DonskerIidBlockLaw
import ProSto.Basics.ArchivedL4CenteredBounds

/-! Actual second moments and derived bounded-increment fourth moments of
finite iid partial sums. The fourth-moment premise is replaced here by a
pointwise bound, which the constructed centered truncations satisfy. -/
open MeasureTheory ProbabilityTheory Filter ProSto.Basics
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

def donskerPartialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, X k ω

theorem donskerPartialSum_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hLp : ∀ k, MemLp (X k) 2 P) (n : ℕ) :
    MemLp (donskerPartialSum X n) 2 P := memLp_finsetSum _ (fun k _ => hLp k)

theorem donskerPartialSum_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (n : ℕ) :
    (∫ ω, (donskerPartialSum X n ω)^2 ∂P) = (n : ℝ)*Var[X 0; P] := by
  have hLp (k : ℕ) : MemLp (X k) 2 P := (heq k).memLp_iff.mpr hL2
  have hmean : (∫ ω, donskerPartialSum X n ω ∂P) = 0 := by
    unfold donskerPartialSum
    rw [integral_finsetSum _ (fun k _ => (hLp k).integrable (by norm_num))]
    simp only [fun k => (heq k).integral_eq, hc, Finset.sum_const_zero]
  have he : donskerPartialSum X n = ∑ k ∈ Finset.range n, X k := by
    funext ω
    simp only [donskerPartialSum, Finset.sum_apply]
  have hv := IndepFun.variance_sum (s := Finset.range n) (fun k _ => hLp k)
    (fun i _ j _ hij => hi.indepFun hij)
  rw [← he] at hv
  have hvar : Var[donskerPartialSum X n; P] = (n : ℝ)*Var[X 0; P] := by
    simpa only [fun k => (heq k).variance_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hv
  have hsm : Measurable (donskerPartialSum X n) := Finset.measurable_sum _ (fun k _ => hm k)
  exact (variance_of_integral_eq_zero (X := donskerPartialSum X n) hsm.aemeasurable hmean).symm.trans hvar

theorem donsker_bounded_partial_fourth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hc : ∀ n, (∫ ω, X n ω ∂P) = 0) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ n ω, |X n ω| ≤ B) (n : ℕ) :
    (∫ ω, (donskerPartialSum X n ω)^4 ∂P) ≤ 3*(B^4+1)^2*(n : ℝ)^2 := by
  have hLp (k : ℕ) : MemLp (X k) 4 P := MemLp.of_bound (hm k).aestronglyMeasurable B
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hB k ω)
  have hbound (k : ℕ) : (∫ ω, (X k ω)^4 ∂P) ≤ B^4 := by
    have hInt := archivedL4Centered_integrable_pow (hLp k) 4 (by omega)
    have hh : (∫ ω, (X k ω)^4 ∂P) ≤ ∫ _ : Ω, B^4 ∂P := by
      apply integral_mono hInt (integrable_const _)
      intro ω
      have hp := pow_le_pow_left₀ (abs_nonneg (X k ω)) (hB k ω) 4
      have heven : |X k ω|^4 = (X k ω)^4 := by
        rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, sq_abs]
        ring
      rwa [heven] at hp
    simpa using hh
  have hb := (archivedL4CenteredSum_moment_bounds X hm hi hLp hc (B^4) hbound n).2
  have he := (donsker_iid_shift_sum_identDistrib P X hm hi heq 1 n).comp
    (u := fun y : ℝ => y^4) (by fun_prop)
  have heint := he.integral_eq
  have hshift : (∫ ω, (archivedL4CenteredSum X n ω)^4 ∂P) =
      ∫ ω, (donskerPartialSum X n ω)^4 ∂P := by
    simpa only [archivedL4CenteredSum, donskerPartialSum, Nat.add_comm, Function.comp_def] using heint
  rw [hshift] at hb
  exact hb

end ProSto.Brownian
