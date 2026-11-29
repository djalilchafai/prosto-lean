import ProSto.Markov.SourceExam2425DirichletFreeField

/-! Repair for stage exam2425-dirichlet-u2c (examen 2024–2025, exercice 2,
question 7 and its solution): for the simple random walk on `ℤ^d`, every
reversible measure `μ` (the standing hypothesis of question 4) is a positive
finite constant `α`, so the density of question 6 is
`exp(-β ∑_{x∼y}(φ(x)-φ(y))²)` with `β = α/(4d)` (edges) or `α/(8d)` (ordered pairs). -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Every reversible weight of the simple random walk on `ℤ^d` is a constant
`α ∈ (0,∞)` ("`α > 0` est la valeur prise par `μ` sur chaque état"). -/
theorem source_exam2425_dirichlet_lattice_reversible_constant (d : ℕ) (hd : 0 < d)
    (μ : (Fin d → ℤ) → ℝ≥0∞) (hμ : SourceReversibleWeight (exam2425LatticeKernel d hd) μ) :
    ∃ α : ℝ≥0∞, α ≠ 0 ∧ α ≠ ⊤ ∧ μ = fun _ => α := by
  let K := exam2425LatticeKernel d hd
  have hsym : ∀ x y, K x y = K y x := latticeWalk_symmetric d hd
  have hfin : ∀ x y, K x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum y).trans_eq (exam2425LatticeKernel_row d hd x))
  have hirr := (latticeWalk_irreducible_reversible_no_law d hd).1
  have hall : ∀ x y, μ y = μ x := by
    intro x y
    let C : Set (Fin d → ℤ) := {z | μ z = μ x}
    have hC : ∀ z ∈ C, ∀ w, 0 < K z w → w ∈ C := by
      intro z hz w hw
      have h : μ z * K z w = μ w * K w z := hμ.2.2 z w
      rw [← hsym w z] at h
      have := (ENNReal.mul_left_inj (by rw [← hsym]; exact hw.ne') (hfin w z)).mp h
      exact this.symm.trans hz
    obtain ⟨n, -, hn⟩ := hirr x y
    exact exam2425_closed_reach K C hC x rfl n y (by convert hn using 2; rfl)
  obtain ⟨z, hz⟩ := hμ.2.1
  refine ⟨μ 0, ?_, hμ.1 0, funext fun x => hall 0 x⟩
  rw [hall z 0]; exact hz.ne'

/-- Question 7 for the exercise's arbitrary reversible measure `μ`: `μ ≡ α` with
`0 < α < ∞`, and `½⟨-Lφ,φ⟩_μ = (α/(8d)) ∑_{ordered x∼y} = (α/(4d)) ∑_{edges}`, so
`exp(-½⟨-Lφ,φ⟩_μ) = exp(-β ∑_{x∼y}(φ(x)-φ(y))²)` with `β = α/(4d) > 0` over edges
(printed value) and `β = α/(8d)` over ordered pairs. -/
theorem source_exam2425_dirichlet_lattice_density_reversible (d : ℕ) (hd : 0 < d)
    (D : Set (Fin d → ℤ)) (hD : D.Finite)
    (hB : (sourceOuterBoundary (exam2425LatticeKernel d hd) D).Finite)
    (μ : (Fin d → ℤ) → ℝ≥0∞) (hμ : SourceReversibleWeight (exam2425LatticeKernel d hd) μ)
    (φ : (Fin d → ℤ) → ℝ) (hφ : ∀ y ∈ sourceOuterBoundary (exam2425LatticeKernel d hd) D, φ y = 0) :
    let K := exam2425LatticeKernel d hd
    let s := (hD.union hB).toFinset
    let adj := fun x y : Fin d → ℤ => ∑ i, (x i - y i).natAbs = 1
    let ordered := ∑ x ∈ s, ∑ y ∈ s, if adj x y then (φ x - φ y)^2 else 0
    let edges := ∑ x ∈ s, ∑ y ∈ s, if adj x y ∧ toLex x < toLex y then (φ x - φ y)^2 else 0
    ∃ α : ℝ≥0∞, α ≠ 0 ∧ α ≠ ⊤ ∧ μ = (fun _ => α) ∧
    (∀ x y, exam2425Gen K x y = (if adj x y then (2 * d : ℝ)⁻¹ else 0) - if x = y then 1 else 0) ∧
    SourceCycleIrreducible K ∧
    (1/2 : ℝ) * exam2425Energy K D hD hB μ φ φ = α.toReal / (8 * d) * ordered ∧
    ordered = 2 * edges ∧
    0 < α.toReal / (4 * d) ∧
    Real.exp (-(1/2) * exam2425Energy K D hD hB μ φ φ) =
      Real.exp (-(α.toReal / (4 * d)) * edges) ∧
    Real.exp (-(1/2) * exam2425Energy K D hD hB μ φ φ) =
      Real.exp (-(α.toReal / (8 * d)) * ordered) := by
  intro K s adj ordered edges
  obtain ⟨α, h0, ht, rfl⟩ := source_exam2425_dirichlet_lattice_reversible_constant d hd μ hμ
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ :=
    source_exam2425_dirichlet_lattice_density d hd D hD hB α h0 ht φ hφ
  exact ⟨α, h0, ht, rfl, h1, h2, h4, h5, h6, h7, h8⟩

end ProSto.Markov
