import ProSto.Brownian.ItoSourceFiniteEnergyElementaryDensity

/-! Actual weighted increment sums are invariant under a finite uniform
refinement. This is a deterministic identity on the original paths, before
any Gaussian/isometry argument or stochastic completion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSource_block_div (M N j : ℕ) (hM : 0 < M) (hj : j < M) :
    (M*N+j)/M=N := by
  rw [Nat.mul_add_div hM,Nat.div_eq_of_lt hj,add_zero]

lemma itoSource_block_increment_sum (f : ℕ → ℝ) (a M : ℕ) :
    (∑ j ∈ Finset.range M, (f (a+j+1)-f (a+j)))=f (a+M)-f a := by
  simpa only [Nat.add_zero,Nat.add_assoc] using Finset.sum_range_sub (fun j => f (a+j)) M

/-- Arbitrary finite-factor refinement, including an empty coarse family
and repeated grid times. No path regularity is needed for this identity. -/
theorem itoSourceElementarySum_uniform_refinement {Ω : Type*}
    (b : ℝ≥0 → Ω → ℝ) (σ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ)
    (M : ℕ) (hM : 0 < M) (N : ℕ) (ω : Ω) :
    itoSourceElementarySum b (fun i => σ (M*i)) U N ω =
      itoSourceElementarySum b σ (fun j => U (j/M)) (M*N) ω := by
  induction N with
  | zero => simp [itoSourceElementarySum]
  | succ N ih =>
    have hblock : (∑ j ∈ Finset.range M,
        U ((M*N+j)/M) ω * (b (σ (M*N+j+1)) ω-b (σ (M*N+j)) ω))=
          U N ω*(b (σ (M*(N+1))) ω-b (σ (M*N)) ω) := by
      calc
        _ = ∑ j ∈ Finset.range M, U N ω *
            (b (σ (M*N+j+1)) ω-b (σ (M*N+j)) ω) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [itoSource_block_div M N j hM (Finset.mem_range.mp hj)]
        _ = U N ω * ∑ j ∈ Finset.range M,
            (b (σ (M*N+j+1)) ω-b (σ (M*N+j)) ω) := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [itoSource_block_increment_sum (fun q => b (σ q) ω) (M*N) M]; congr 2 <;> omega
    have ih' := ih
    unfold itoSourceElementarySum at ih' ⊢
    rw [Finset.sum_range_succ]
    rw [Nat.mul_succ,Finset.sum_range_add]
    rw [← ih',hblock]

lemma itoSourceDyadicGrid_refinement (T : ℝ≥0) (m k i : ℕ) :
    itoSourceDyadicGrid T m i=itoSourceDyadicGrid T (m+k) (2^k*i) := by
  apply NNReal.eq
  simp only [itoSourceDyadicGrid,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast]
  push_cast
  rw [pow_add]
  field_simp

end
end ProSto.Brownian
