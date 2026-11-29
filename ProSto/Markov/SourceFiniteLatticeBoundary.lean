import ProSto.Markov.SourceLatticeWalkTransition
import ProSto.Markov.DirichletSourcePathControl

/-! Nearest-neighbor outer boundary of a finite lattice domain, Markov 1439–1443. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {d : ℕ}
local notation "Lat" => Fin d → ℤ

/-- The positive-transition boundary of the simple lattice walk is exactly
the exterior vertices at ℓ¹-distance one from a domain vertex. It and the
closure are finite for every finite domain, including the empty domain. -/
theorem lattice_walk_outer_boundary (hd : 0 < d) (D : Set Lat) :
    let K := fun x y : Lat => latticeWalkStepKernel d hd x {y}
    let B := sourceOuterBoundary K D
    B = {y | y ∉ D ∧ ∃ x ∈ D, ∑ i, (x i - y i).natAbs = 1} ∧
      (D.Finite → B.Finite ∧ (D ∪ B).Finite) := by
  classical
  let K := fun x y : Lat => latticeWalkStepKernel d hd x {y}
  let B := sourceOuterBoundary K D
  have hedge (x y : Lat) : 0 < K x y ↔ ∑ i, (x i - y i).natAbs = 1 := by
    dsimp [K]
    rw [latticeWalkStepKernel_atom]
    split_ifs <;> simp_all [ENNReal.mul_ne_top]
  refine ⟨Set.ext (fun y => and_congr_right (fun _ => exists_congr (fun x =>
    and_congr_right (fun _ => hedge x y)))),?_⟩
  intro hD
  have hs : B ⊆ (fun p : Lat × Lat => p.1 + p.2) '' (D ×ˢ (latticeStepDirections d : Set Lat)) := by
    rintro y ⟨_,x,hx,hxy⟩
    refine ⟨(x,y-x),⟨hx,?_⟩,by dsimp; abel⟩
    apply (mem_latticeStepDirections_iff _).mpr
    have habs (i : Fin d) : (y i - x i).natAbs = (x i - y i).natAbs := by
      rw [← neg_sub (x i) (y i),Int.natAbs_neg]
    simpa only [Pi.sub_apply,habs] using (hedge x y).mp hxy
  have hB := ((hD.prod (latticeStepDirections d).finite_toSet).image _).subset hs
  exact ⟨hB,hD.union hB⟩

end ProSto.Markov
