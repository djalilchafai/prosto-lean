import ProSto.Basics.ArchivedL4CenteredBounds

/-! Corrected archived fourth-moment rate for the literal averages of the
original variables, with centering explicitly added. -/
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem archivedL4CenteredAverage_memLp (X : ℕ → Ω → ℝ)
    (hX : ∀ k, MemLp (X k) 4 P) (n : ℕ) :
    MemLp (archivedL4CenteredAverage X n) 4 P := by
  convert! (archivedL4CenteredSum_memLp X hX n).const_mul (n:ℝ)⁻¹ using 1
  funext ω
  simp [archivedL4CenteredAverage,div_eq_mul_inv,mul_comm]

theorem archivedL4CenteredAverage_fourth_moment_eq (X : ℕ → Ω → ℝ) (n : ℕ) :
    (∫ ω, archivedL4CenteredAverage X n ω^4 ∂P) =
      (∫ ω, archivedL4CenteredSum X n ω^4 ∂P)/(n:ℝ)^4 := by
  have he : (fun ω => archivedL4CenteredAverage X n ω^4) =
      fun ω => ((n:ℝ)^4)⁻¹ * archivedL4CenteredSum X n ω^4 := by
    funext ω
    dsimp only [archivedL4CenteredAverage]
    rw [div_pow,div_eq_mul_inv]
    ring
  rw [he,integral_const_mul]
  ring

theorem archivedL4CenteredAverage_fourth_moment_bound (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 4 P) (h0 : ∀ k, (∫ ω, X k ω ∂P)=0)
    (C : ℝ) (hC : ∀ k, (∫ ω, X k ω^4 ∂P) ≤ C) (n : ℕ) :
    (∫ ω, archivedL4CenteredAverage X n ω^4 ∂P) ≤ 3*(C+1)^2/(n:ℝ)^2 := by
  by_cases hn : n=0
  · subst n
    simp [archivedL4CenteredAverage]
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  rw [archivedL4CenteredAverage_fourth_moment_eq]
  calc
    _ ≤ (3*(C+1)^2*(n:ℝ)^2)/(n:ℝ)^4 :=
      div_le_div_of_nonneg_right (archivedL4CenteredSum_moment_bounds X hm hi hX h0 C hC n).2
        (by positivity)
    _ = _ := by field_simp <;> ring

theorem archivedL4CenteredAverage_fourth_moment_summable (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 4 P) (h0 : ∀ k, (∫ ω, X k ω ∂P)=0)
    (C : ℝ) (hC : ∀ k, (∫ ω, X k ω^4 ∂P) ≤ C) :
    Summable (fun n => ∫ ω, archivedL4CenteredAverage X n ω^4 ∂P) := by
  have hs : Summable (fun n : ℕ => 3*(C+1)^2/(n:ℝ)^2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))).mul_left (3*(C+1)^2)
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => by positivity))
    (fun n => archivedL4CenteredAverage_fourth_moment_bound X hm hi hX h0 C hC n) hs

theorem archivedL4CenteredAverage_fourth_moment_bigO (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 4 P) (h0 : ∀ k, (∫ ω, X k ω ∂P)=0)
    (C : ℝ) (hC : ∀ k, (∫ ω, X k ω^4 ∂P) ≤ C) :
    IsBigO atTop (fun n => ∫ ω, archivedL4CenteredAverage X n ω^4 ∂P)
      (fun n : ℕ => 1/(n:ℝ)^2) := by
  apply IsBigO.of_bound (3*(C+1)^2)
  filter_upwards [] with n
  have hp : 0 ≤ ∫ ω, archivedL4CenteredAverage X n ω^4 ∂P :=
    integral_nonneg (fun ω => by positivity)
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp,
    abs_of_nonneg (by positivity : 0≤1/(n:ℝ)^2),mul_one_div] using
      archivedL4CenteredAverage_fourth_moment_bound X hm hi hX h0 C hC n
end ProSto.Basics
