import ProSto.Basics.StableLevyJ1RealFiniteJumpContinuity

/-! Removing zero marks from a real-time finite jump vector preserves its
actual path. Active knots inside the horizon then give the genuine finite
interior-knot model, with no bound on the sizes of its nonzero marks. -/
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1RealFiniteJumpPath_supported (k : ℕ) (u z : Fin k → ℝ)
    (A : Finset (Fin k)) (hz : ∀ i,i ∉ A → z i = 0) :
    stableLevyJ1RealFiniteJumpPath u z =
      stableLevyJ1RealFiniteJumpPath (fun j : Fin A.card => u (A.orderIsoOfFin rfl j).val)
        (fun j : Fin A.card => z (A.orderIsoOfFin rfl j).val) := by
  classical
  apply StableLevyJ1Path.ext
  funext t
  simp_rw [stableLevyJ1RealFiniteJumpPath_apply]
  let f := fun i : Fin k => if u i ≤ (t : ℝ) then z i else 0
  calc
    _ = ∑ i ∈ A,f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      dsimp only [f]
      rw [hz i hnot]
      split_ifs <;> rfl
    _ = ∑ i : A,f i.val := Finset.sum_subtype A (fun _ => Iff.rfl) f
    _ = _ := (Fintype.sum_equiv (A.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)).symm

theorem stableLevyJ1RealFiniteJumpPath_supported_interior (k : ℕ) (u z : Fin k → ℝ)
    (A : Finset (Fin k)) (hz : ∀ i,i ∉ A → z i = 0)
    (hu : ∀ i,i ∈ A → 0 < u i ∧ u i < 1) :
    stableLevyJ1RealFiniteJumpPath u z =
      stableLevyJ1FiniteJumpPath (fun j : Fin A.card => stableLevyJ1ClippedTime (u (A.orderIsoOfFin rfl j).val))
        (fun j : Fin A.card => z (A.orderIsoOfFin rfl j).val) := by
  rw [stableLevyJ1RealFiniteJumpPath_supported k u z A hz]
  apply StableLevyJ1Path.ext
  funext t
  change (∑ j : Fin A.card,(if u (A.orderIsoOfFin rfl j).val ≤ 1 then z (A.orderIsoOfFin rfl j).val else 0)*
    stableLevyJ1CutJump (stableLevyJ1ClippedTime (u (A.orderIsoOfFin rfl j).val)) t) =
    ∑ j : Fin A.card,z (A.orderIsoOfFin rfl j).val*stableLevyJ1CutJump (stableLevyJ1ClippedTime (u (A.orderIsoOfFin rfl j).val)) t
  apply Finset.sum_congr rfl
  intro j hj
  change (if u (A.orderIsoOfFin rfl j).val ≤ 1 then _ else _)*_ = _
  rw [ite_eq_left (hu _ (A.orderIsoOfFin rfl j).property).2.le]

end ProSto.Basics
