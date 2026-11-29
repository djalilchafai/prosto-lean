import ProSto.Basics.ArchivedL4CenteredMoments

/-! Corrected archived independent-L4 argument: finite partial sums, their
independence from the next summand, and the actual quadratic/fourth-moment
bounds. Variables need not be identically distributed. -/
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem archivedL4CenteredSum_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    archivedL4CenteredSum X (n+1) ω = archivedL4CenteredSum X n ω + X (n+1) ω := by
  simp [archivedL4CenteredSum,Finset.sum_range_succ]

theorem archivedL4CenteredSum_memLp (X : ℕ → Ω → ℝ)
    (hX : ∀ k, MemLp (X k) 4 P) (n : ℕ) :
    MemLp (archivedL4CenteredSum X n) 4 P :=
  memLp_finsetSum (Finset.range n) (fun k _ => hX (k+1))

theorem archivedL4CenteredSum_mean_zero (X : ℕ → Ω → ℝ)
    (hX : ∀ k, MemLp (X k) 4 P) (h0 : ∀ k, (∫ ω, X k ω ∂P)=0) (n : ℕ) :
    (∫ ω, archivedL4CenteredSum X n ω ∂P)=0 := by
  unfold archivedL4CenteredSum
  rw [integral_finsetSum _ (fun k _ => (hX (k+1)).integrable (by norm_num))]
  simp [h0]

theorem archivedL4CenteredSum_indep_next (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P) (n : ℕ) :
    IndepFun (archivedL4CenteredSum X n) (X (n+1)) P := by
  have hh : iIndepFun (fun k => X (k+1)) P := hi.precomp Nat.succ_injective
  convert! hh.indepFun_sum_range_succ (fun k => hm (k+1)) n using 1
  funext ω
  simp [archivedL4CenteredSum]

theorem archivedL4Centered_second_le_fourth_add_one {Y : Ω → ℝ}
    (hY : MemLp Y 4 P) :
    (∫ ω, Y ω^2 ∂P) ≤ (∫ ω, Y ω^4 ∂P)+1 := by
  have h2 := archivedL4Centered_integrable_pow hY 2 (by omega)
  have h4 := archivedL4Centered_integrable_pow hY 4 (by omega)
  calc
    (∫ ω, Y ω^2 ∂P) ≤ ∫ ω, Y ω^4+1 ∂P := by
      apply integral_mono h2 (h4.add (integrable_const 1))
      intro ω
      change Y ω^2 ≤ Y ω^4+1
      nlinarith [sq_nonneg (Y ω^2-1),sq_nonneg (Y ω)]
    _ = (∫ ω, Y ω^4 ∂P)+1 := by
      rw [archivedL4Centered_integral_add h4 (integrable_const 1)]
      simp

theorem archivedL4CenteredSum_moment_bounds (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 4 P) (h0 : ∀ k, (∫ ω, X k ω ∂P)=0)
    (C : ℝ) (hC : ∀ k, (∫ ω, X k ω^4 ∂P) ≤ C) (n : ℕ) :
    (∫ ω, archivedL4CenteredSum X n ω^2 ∂P) ≤ (n:ℝ)*(C+1) ∧
    (∫ ω, archivedL4CenteredSum X n ω^4 ∂P) ≤ 3*(C+1)^2*(n:ℝ)^2 := by
  have hC0 : 0 ≤ C := (integral_nonneg (fun ω => by positivity : ∀ ω, 0 ≤ X 0 ω^4)).trans (hC 0)
  have hK0 : 0 ≤ C+1 := by linarith
  induction n with
  | zero => simp [archivedL4CenteredSum]
  | succ n ih =>
    have hMem := archivedL4CenteredSum_memLp X hX n
    have hMean := archivedL4CenteredSum_mean_zero X hX h0 n
    have hInd := archivedL4CenteredSum_indep_next X hm hi n
    have h2 := archivedL4Centered_add_second_moment hMem (hX (n+1)) hInd hMean (h0 (n+1))
    have h4 := archivedL4Centered_add_fourth_moment hMem (hX (n+1)) hInd hMean (h0 (n+1))
    have hx2 : (∫ ω, X (n+1) ω^2 ∂P) ≤ C+1 :=
      (archivedL4Centered_second_le_fourth_add_one (hX (n+1))).trans (by linarith [hC (n+1)])
    have hx2pos : 0 ≤ ∫ ω, X (n+1) ω^2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
    have hcross : (∫ ω, archivedL4CenteredSum X n ω^2 ∂P)*(∫ ω, X (n+1) ω^2 ∂P) ≤
        (n:ℝ)*(C+1)*(C+1) :=
      mul_le_mul ih.1 hx2 hx2pos (mul_nonneg (Nat.cast_nonneg _) hK0)
    constructor
    · simpa only [archivedL4CenteredSum_succ,Nat.cast_add,Nat.cast_one] using
        h2.trans_le (by nlinarith [ih.1])
    · have hbase : C ≤ 3*(C+1)^2 := by nlinarith [sq_nonneg C]
      have hh : (∫ ω, (archivedL4CenteredSum X n ω+X (n+1) ω)^4 ∂P) ≤
          3*(C+1)^2*((n:ℝ)+1)^2 := by
        rw [h4]
        nlinarith [ih.2,hC (n+1),hcross]
      simpa only [archivedL4CenteredSum_succ,Nat.cast_add,Nat.cast_one] using hh
end ProSto.Basics
