import ProSto.Martingales.ContinuousLocalGridTransform
import ProSto.Martingales.ContinuousLocalDyadicGrids

/-! Actual finite-grid refinement identities. Coarse left sums are expressed
as predictable weighted fine-grid sums by telescoping actual subincrements.
No desired integral equality is imposed on the eventual dyadic application. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

private lemma continuousLocal_block_telescope (f : ℕ → ℝ) (p r : ℕ) :
    (∑ i ∈ Finset.range r, (f (p+i+1)-f (p+i)))=f (p+r)-f p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [Nat.add_assoc]
    ring

lemma continuousLocal_gridLeft_refinement {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a b : ℕ → ℝ≥0) (r : ℕ) (hr : 0 < r)
    (href : ∀ j, b (j*r)=a j) (N : ℕ) (ω : Ω) :
    continuousLocal_gridTransform M b (fun i => M (a (i/r))) (N*r) ω=
      continuousLocal_gridTransform M a (fun i => M (a i)) N ω := by
  unfold continuousLocal_gridTransform continuousLocal_gridTerm
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,ih]
    congr 1
    calc
      (∑ i ∈ Finset.range r, M (a ((N*r+i)/r)) ω*(M (b (N*r+i+1)) ω-M (b (N*r+i)) ω))=
          M (a N) ω*∑ i ∈ Finset.range r, (M (b (N*r+i+1)) ω-M (b (N*r+i)) ω) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hfloor : (N*r+i)/r=N := by
          rw [Nat.mul_comm N r,Nat.mul_add_div hr,Nat.div_eq_of_lt hir,Nat.add_zero]
        rw [hfloor]
      _ = _ := by
        rw [continuousLocal_block_telescope (fun j => M (b j) ω) (N*r) r]
        have he : N*r+r=(N+1)*r := by ring
        rw [he,href (N+1),href N]

/-- Actual dyadic coarse sums agree with their concrete fine-grid expansion.
The refinement hypothesis of the generic algebra lemma is discharged. -/
lemma continuousLocal_dyadic_left_refinement {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n m : ℕ) (ω : Ω) :
    continuousLocal_gridTransform M (continuousLocal_dyadicGrid T (n+m))
      (fun i => M (continuousLocal_dyadicGrid T n (i/(2 : ℕ)^m))) ((2 : ℕ)^(n+m)) ω=
      continuousLocal_gridTransform M (continuousLocal_dyadicGrid T n)
        (fun i => M (continuousLocal_dyadicGrid T n i)) ((2 : ℕ)^n) ω := by
  rw [pow_add]
  exact continuousLocal_gridLeft_refinement M _ _ ((2 : ℕ)^m) (by positivity)
    (fun j => continuousLocal_dyadicGrid_refine T n m j) ((2 : ℕ)^n) ω

end
end ProSto.Martingales
