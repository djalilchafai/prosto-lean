import ProSto.Markov.SourcePolyaLatticeClassification
import ProSto.Markov.SourceSimpleWalkPeriods
import ProSto.Markov.SourceTranslationInvariantCountingWalk

/-! Classification of the simple random walk on `ℤᵈ`, French Markov chapter
`ch-markov.tex` lines 3994–4058 ("Marche aléatoire simple sur ℤᵈ"):
no positive recurrence (all states transient or all null recurrent), period two,
vanishing odd returns, and the dimension threshold for recurrence. The walk is the
kernel `latticeWalkStepKernel d hd` of example `xp:mas` (uniform signed coordinate
steps, `P(x,y) = 1/(2d)` iff `|x-y|₁ = 1`). -/
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem lattice_row (d : ℕ) (hd : 0 < d) (a : Fin d → ℤ) :
    ∑' b, latticeWalkStepKernel d hd a {b} = 1 :=
  probabilityMeasure_atom_sum (latticeWalkStepKernel d hd a)
    ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure a)

private theorem lattice_symm (d : ℕ) (hd : 0 < d) (a b : Fin d → ℤ) :
    latticeWalkStepKernel d hd a {b} = latticeWalkStepKernel d hd b {a} := by
  have sym (i : Fin d) : (a i - b i).natAbs = (b i - a i).natAbs := by
    rw [← neg_sub (b i), Int.natAbs_neg]
  simp only [latticeWalkStepKernel_atom, sym]

/-- Lines 3994–3995. For the simple random walk on `ℤᵈ`, `d ≥ 1`, no state is
positive recurrent (the counting measure is invariant and has infinite mass), and
consequently either all states are null recurrent or all states are transient. -/
theorem source_lattice_walk_transient_or_null_recurrent (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let hr := lattice_row d hd
    (∀ x, ¬ chapterPositiveRecurrent K hr x) ∧
      ((∀ x, chapterNullRecurrent K hr x) ∨ (∀ x, sourceStateTransient K hr x)) := by
  intro K hr
  have hirr := (polya_lattice_walk_classification d hd).1
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have inv : InvariantENNWeight K (fun _ => 1) := by
    intro y
    simp only [mul_one]
    have := hr y
    simpa only [K, lattice_symm d hd _ y] using this
  have no (x : Fin d → ℤ) : ¬ chapterPositiveRecurrent K hr x := by
    rintro ⟨hrec, fin⟩
    have h := invariantWeight_total_eq_mass_mul_meanReturnTime K hr (fun _ => 1) inv
      (fun _ => ENNReal.one_ne_top) ⟨0, zero_lt_one⟩ hirr x
      ((sourceStateRecurrent_iff_actual_return _ _ _).mp hrec)
    simp only [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, one_mul] at h
    exact fin.ne h.symm
  refine ⟨no, ?_⟩
  by_cases hrec : sourceStateRecurrent K hr 0
  · left
    intro x
    have hx := sourceStateRecurrent_of_leads K hr hrec (hirr 0 x)
    exact ⟨hx, by_contra (fun ht => no x ⟨hx, lt_top_iff_ne_top.mpr ht⟩)⟩
  · right
    intro x
    apply (sourceStateTransient_iff_not_recurrent K hr x).mpr
    exact fun hx => hrec (sourceStateRecurrent_of_leads K hr hx (hirr x 0))

/-- Line 3995. The period of every state of the simple walk on `ℤᵈ` is two. -/
theorem source_lattice_walk_period_two (d : ℕ) (hd : 0 < d) (x : Fin d → ℤ) :
    sourceKernelPeriod (fun a b : Fin d → ℤ => (latticeWalkStepKernel d hd a {b}).toReal) x = 2 :=
  simple_integer_lattice_period d hd x

private theorem lattice_parity (d : ℕ) (hd : 0 < d) (n : ℕ) (x y : Fin d → ℤ)
    (h : countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n x y ≠ 0) :
    (∑ j, (y j : ZMod 2)) = (∑ j, (x j : ZMod 2)) + n := by
  induction n generalizing y with
  | zero =>
    simp only [countableKernelPower, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    subst h; simp
  | succ n ih =>
    change (∑' z, _ * _) ≠ 0 at h
    obtain ⟨z, hz⟩ := (ENNReal.tsum_eq_zero.not).mp h |> not_forall.mp
    have h1 : countableKernelPower _ n x z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : latticeWalkStepKernel d hd z {y} ≠ 0 := right_ne_zero_of_mul hz
    rw [latticeWalkStepKernel_displacement, latticeStepUniformLaw_atom] at h2
    have hm : y - z ∈ latticeStepDirections d := by
      by_contra hn; simp [hn] at h2
    obtain ⟨⟨j, sgn⟩, _, he⟩ := Finset.mem_image.mp hm
    have hb : y = z + signedCoordinateStep (j, sgn) := by rw [he]; abel
    rw [hb]
    simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, ih z h1, Nat.cast_succ]
    cases sgn <;> simp [signedCoordinateStep, apply_ite, add_assoc]

/-- Lines 4041–4042. `Pⁿ(x,y)` vanishes unless the coordinate sums of `y-x` and
`n` have the same parity; in particular `P^{2n+1}(0,0) = 0` for all `n,d`. -/
theorem source_lattice_walk_parity_and_odd_returns (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    (∀ n x y, countableKernelPower K n x y ≠ 0 →
      (∑ j, (y j : ZMod 2)) = (∑ j, (x j : ZMod 2)) + n) ∧
    (∀ n x, countableKernelPower K (2*n+1) x x = 0) := by
  intro K
  refine ⟨lattice_parity d hd, fun n x => ?_⟩
  by_contra h
  have e := lattice_parity d hd (2*n+1) x x h
  have : ((2*n+1 : ℕ) : ZMod 2) = 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    simp [show (2 : ZMod 2) = 0 by decide]
  rw [this] at e
  exact absurd (add_eq_left.mp e.symm) (by decide)

/-- Lines 4042–4045 (case `d = 1`, example `xp:mas-Z`): `G(0,0) = ∞`, hence
recurrence. -/
theorem source_lattice_walk_one_dimension_recurrence :
    let K := fun x y : Fin 1 → ℤ => latticeWalkStepKernel 1 (by decide) x {y}
    kernelGreenPotential K 0 0 = ⊤ ∧ (∀ x, sourceStateRecurrent K (lattice_row 1 (by decide)) x) := by
  have h := (polya_lattice_walk_classification 1 (by decide)).2.1 (by decide)
  exact ⟨(h 0).1, fun x => (h x).2⟩

/-- Lines 4052–4053. In dimension `d = 2`, `G(0,0) = ∑ₙ Pⁿ(0,0) = ∞`, with the even
diagonal equal to the square of the one-dimensional one, and the kernel is recurrent
(every state recurrent). -/
theorem source_lattice_walk_planar_green_recurrence :
    let K := fun x y : Fin 2 → ℤ => latticeWalkStepKernel 2 (by decide) x {y}
    (∀ n, countableKernelPower K n 0 0 = countableKernelPower symmetricIntegerWalkKernel n 0 0 ^ 2) ∧
    kernelGreenPotential K 0 0 = ⊤ ∧ (∀ x, sourceStateRecurrent K (lattice_row 2 (by decide)) x) := by
  have h := lattice_walk_planar_recurrence (0 : Fin 2 → ℤ)
  exact ⟨h.1, h.2.1, fun x => (lattice_walk_planar_recurrence x).2.2⟩

/-- Lines 4053–4058. The simple walk is transient for `d = 3` and for every `d > 3`
(Green function finite at every state). -/
theorem source_lattice_walk_transient_dim_ge_three (d : ℕ) (hd : 3 ≤ d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d (by omega) x {y}
    ∀ x, sourceStateTransient K (lattice_row d (by omega)) x ∧ kernelGreenPotential K x x < ⊤ :=
  lattice_walk_high_dimensional_transience d hd

/-- Lines 4098–4099 (final sentence) and 3994–3995: all states are null recurrent if
`d ≤ 2`, and all transient if `d ≥ 3`. -/
theorem source_lattice_walk_null_recurrent_or_transient_by_dimension (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let hr := lattice_row d hd
    (d ≤ 2 → ∀ x, chapterNullRecurrent K hr x) ∧ (3 ≤ d → ∀ x, sourceStateTransient K hr x) := by
  intro K hr
  have hc := polya_lattice_walk_classification d hd
  have hn := (source_lattice_walk_transient_or_null_recurrent d hd).1
  refine ⟨fun low x => ⟨(hc.2.1 low x).2, ?_⟩, fun high x => (hc.2.2 high x).2⟩
  by_contra ht
  exact hn x ⟨(hc.2.1 low x).2, lt_top_iff_ne_top.mpr ht⟩

end ProSto.Markov
