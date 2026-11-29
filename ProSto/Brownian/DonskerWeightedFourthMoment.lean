import ProSto.Brownian.DonskerBoundedMoments
import ProSto.Brownian.DonskerIidPartialMoments

/-! The quantitative fourth-moment estimate for bounded centered
independent increments with deterministic weights. It is proved by expanding
actual fourth powers and factoring mixed terms by independence. -/
open MeasureTheory ProbabilityTheory Filter ProSto.Basics
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_weighted_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hc : ∀ k, (∫ ω, X k ω ∂P) = 0) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k ω, |X k ω| ≤ B) (a : ℕ → ℝ) (n : ℕ) :
    (∫ ω, (∑ k ∈ Finset.range n, a k * X k ω)^2 ∂P) ≤
        B^2*(∑ k ∈ Finset.range n, (a k)^2) ∧
    (∫ ω, (∑ k ∈ Finset.range n, a k * X k ω)^4 ∂P) ≤
        3*B^4*(∑ k ∈ Finset.range n, (a k)^2)^2 := by
  let W := fun k ω => a k * X k ω
  have hbase (k : ℕ) := donsker_bounded_moments P (X k) (hm k) B hB0 (hB k)
  have hWm (k : ℕ) : Measurable (W k) := (hm k).const_mul _
  have hWlp (k : ℕ) : MemLp (W k) 4 P := (hbase k).1.const_smul (a k)
  have hWi : iIndepFun W P := hi.comp (fun k x => a k*x) (fun _ => by fun_prop)
  have hW0 (k : ℕ) : (∫ ω, W k ω ∂P) = 0 := by
    change (∫ ω, a k*X k ω ∂P) = 0
    rw [integral_const_mul, hc, mul_zero]
  have hW2 (k : ℕ) : (∫ ω, (W k ω)^2 ∂P) ≤ B^2*(a k)^2 := by
    change (∫ ω, (a k*X k ω)^2 ∂P) ≤ _
    simp_rw [mul_pow]
    rw [integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hbase k).2.1 (sq_nonneg (a k))]
  have hW4 (k : ℕ) : (∫ ω, (W k ω)^4 ∂P) ≤ B^4*(a k)^4 := by
    change (∫ ω, (a k*X k ω)^4 ∂P) ≤ _
    simp_rw [mul_pow]
    rw [integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hbase k).2.2 (by positivity : 0 ≤ (a k)^4)]
  have hSmem (j : ℕ) : MemLp (donskerPartialSum W j) 4 P :=
    memLp_finsetSum _ (fun k _ => hWlp k)
  have hSmean (j : ℕ) : (∫ ω, donskerPartialSum W j ω ∂P) = 0 := by
    unfold donskerPartialSum
    rw [integral_finsetSum _ (fun k _ => (hWlp k).integrable (by norm_num))]
    simp only [hW0, Finset.sum_const_zero]
  have hInd (j : ℕ) : IndepFun (donskerPartialSum W j) (W j) P := by
    have he : donskerPartialSum W j = ∑ k ∈ Finset.range j, W k := by
      funext ω
      simp only [donskerPartialSum, Finset.sum_apply]
    rw [he]
    exact hWi.indepFun_sum_range_succ hWm j
  change (∫ ω, (donskerPartialSum W n ω)^2 ∂P) ≤ _ ∧
    (∫ ω, (donskerPartialSum W n ω)^4 ∂P) ≤ _
  induction n with
  | zero => simp [donskerPartialSum]
  | succ n ih =>
    have h2 := archivedL4Centered_add_second_moment (hSmem n) (hWlp n) (hInd n) (hSmean n) (hW0 n)
    have h4 := archivedL4Centered_add_fourth_moment (hSmem n) (hWlp n) (hInd n) (hSmean n) (hW0 n)
    have hA : 0 ≤ ∑ k ∈ Finset.range n, (a k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hcross : (∫ ω, (donskerPartialSum W n ω)^2 ∂P)*(∫ ω, (W n ω)^2 ∂P) ≤
        B^4*(∑ k ∈ Finset.range n, (a k)^2)*(a n)^2 := by
      have hh := mul_le_mul ih.1 (hW2 n)
        (integral_nonneg (fun _ => sq_nonneg _)) (mul_nonneg (sq_nonneg B) hA)
      nlinarith
    have he (ω : Ω) : donskerPartialSum W (n+1) ω = donskerPartialSum W n ω + W n ω := by
      simp only [donskerPartialSum, Finset.sum_range_succ]
    simp_rw [he]
    rw [h2, h4, Finset.sum_range_succ]
    constructor
    · nlinarith [ih.1, hW2 n]
    · nlinarith [ih.2, hW4 n, hcross, sq_nonneg (B^2*(a n)^2)]

end ProSto.Brownian
