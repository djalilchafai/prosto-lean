import ProSto.Markov.SourceFiniteLatticeExitBlocks
import ProSto.Markov.SourceGreenGeneratorInverse
import ProSto.Markov.SourceKakutaniDirichletClauses

/-! Specialization of Kakutani's theorem to the simple lattice walk and
the displayed discrete Laplacian, French Markov lines 1454–1457. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- In every positive dimension, on a nonempty finite lattice domain the
actual first-boundary-hit expectation is the unique Dirichlet solution, and
the generator on every test is the ordinary neighbor average minus its value. -/
theorem lattice_kakutani_discrete_laplacian {d : ℕ} (hd : 0 < d) (D : Set (Fin d → ℤ))
    (hD : D.Finite) (hn : D.Nonempty) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let B := sourceOuterBoundary K D
    let hK := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)
    let N := fun x : Fin d → ℤ => (latticeStepDirections d).image (fun v => x+v)
    B.Finite ∧ B.Nonempty ∧
      (∀ (g : B → ℝ), let f : ↥(D ∪ B) → ℝ := fun x =>
        ∫ ω, sourceDirichletExitPayoff B g ω ∂homogeneousMarkovPathMeasure K hK x
        sourceDirichletSolution K D g f ∧ ∀ u, sourceDirichletSolution K D g u → u = f) ∧
      (∀ x y, y ∈ N x ↔ ∑ i, (y i - x i).natAbs = 1) ∧
      ∀ (f : (Fin d → ℤ) → ℝ) x,
        HasSum (fun y => greenGeneratorEntry K x y * f y)
          ((2 * (d : ℝ))⁻¹ * ∑ y ∈ N x, f y - f x) := by
  classical
  let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
  let B := sourceOuterBoundary K D
  let hK := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
    ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)
  obtain ⟨_,_,_,hb,_,hexit⟩ := lattice_walk_finite_domain_exit_blocks hd D hD
  have hbn : B.Nonempty := by
    by_contra! h
    have he : B = ∅ := h
    obtain ⟨x,hx⟩ := hn
    have hh := hexit x (Or.inl hx)
    change homogeneousMarkovPathMeasure K hK x {ω | sourcePathFirstHit B ω < ⊤} = 1 at hh
    simp [he,lt_top_iff_ne_top,sourcePathFirstHit_eq_top_iff] at hh
  refine ⟨hb,hbn,fun g => dirich_full_source_theorem K hK D hD hn hb hbn
    (fun x hx => (dirichlet_exit_probability_one_iff _ B).mp (hexit x hx)) g,?_,?_⟩
  · intro x y
    change y ∈ (latticeStepDirections d).image (fun v => x+v) ↔ _
    rw [← show y-x ∈ latticeStepDirections d ↔ ∑ i, (y i-x i).natAbs=1 from
      mem_latticeStepDirections_iff _]
    constructor
    · intro hy
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hy
      rw [show y-x=v by rw [←he]; abel]
      exact hv
    · exact fun h => Finset.mem_image.mpr ⟨y-x,h,by abel⟩
  · intro f x
    have hg := latticeWalk_generator_laplacian d hd x f
    have he : ∑ y ∈ (latticeStepDirections d).image (fun v => x+v), f y =
        ∑ v ∈ latticeStepDirections d, f (x+v) := Finset.sum_image (fun a _ b _ h => add_left_cancel h)
    rw [he]
    have hd' : (2 * (d : ℝ)) ≠ 0 := by positivity
    convert hg using 1
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,latticeStepDirections_card,Nat.cast_mul,Nat.cast_ofNat,mul_sub,←mul_assoc,inv_mul_cancel₀ hd',one_mul]

end ProSto.Markov
