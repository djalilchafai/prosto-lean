import ProSto.Markov.LatticePlanarReturnGreen
import ProSto.Markov.SourceCountableRecurrentLiouville

/-! Pólya's dimension threshold for the uniform signed-coordinate lattice walk. -/
open Filter MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private def lat (d : ℕ) (hd : 0<d) (x y : Fin d → ℤ) := latticeWalkStepKernel d hd x {y}
private def move {d : ℕ} (i : Fin d) (a : ℤ) : Fin d → ℤ := fun j => if j=i then a else 0

private theorem leads_move {d : ℕ} (hd : 0<d) (x : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    sourceKernelLeads (lat d hd) x (x+move i a) := by
  have step (t : ℤ) (b : Bool) : sourceKernelLeads (lat d hd) (x+move i t) (x+move i (t+if b then 1 else -1)) := by
    let z := x+move i t
    have eq : x+move i (t+if b then 1 else -1) = z+signedCoordinateStep (i,b) := by
      funext j
      by_cases h : j=i <;> cases b <;> simp [move,z,signedCoordinateStep,h,add_assoc]
    rw [eq]
    refine ⟨1,by decide,?_⟩
    have hm : signedCoordinateStep (i,b) ∈ latticeStepDirections d :=
      Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩
    change 0 < countableKernelPower (lat d hd) 1 z (z+signedCoordinateStep (i,b))
    simp [lat,countableKernelPower_one,latticeWalkStepKernel_displacement,latticeStepUniformLaw_atom,hm,ENNReal.mul_ne_top]
  have zero : move i 0 = 0 := by ext j; simp [move]
  induction a using Int.induction_on with
  | zero =>
    rw [zero,add_zero]
    simpa [zero] using sourceKernelLeads_trans (lat d hd) (step 0 true) (step 1 false)
  | succ n ih => exact sourceKernelLeads_trans _ ih (step n true)
  | pred n ih => exact sourceKernelLeads_trans _ ih (step (-(n:ℤ)) false)

private theorem all_leads {d : ℕ} (hd : 0<d) (x y : Fin d → ℤ) : sourceKernelLeads (lat d hd) x y := by
  let δ (i : Fin d) := move i (y i-x i)
  have reach (F : Finset (Fin d)) : sourceKernelLeads (lat d hd) x (x+ ∑ i ∈ F,δ i) := by
    induction F using Finset.induction_on with
    | empty =>
      have hz : move (⟨0,hd⟩ : Fin d) 0 = 0 := by ext j; simp [move]
      simpa [hz] using leads_move hd x (⟨0,hd⟩ : Fin d) 0
    | @insert j F hj ih =>
      rw [Finset.sum_insert hj]
      convert sourceKernelLeads_trans _ ih (leads_move hd (x+∑ i ∈ F,δ i) j (y j-x j)) using 1
      dsimp [δ]
      abel
  have he : x+∑ i,δ i=y := by
    funext j
    simp [δ,move,Finset.sum_apply]
  simpa [he] using reach Finset.univ

private theorem lattice_one_integer_power (n : ℕ) (x y : Fin 1 → ℤ) :
    countableKernelPower (lat 1 (by decide)) n x y =
      countableKernelPower symmetricIntegerWalkKernel n (x 0) (y 0) := by
  have atom (a b : Fin 1 → ℤ) : lat 1 (by decide) a b = symmetricIntegerWalkKernel (a 0) (b 0) := by
    rw [lat,latticeWalkStepKernel_atom,symmetricIntegerWalkKernel,integerWalkStepKernel_diagonals,ENNReal.one_sub_inv_two]
    simp only [Fin.sum_univ_one,Nat.cast_one,mul_one]
    split_ifs <;> first | rfl | omega
  induction n generalizing x y with
  | zero =>
    have he : x=y ↔ x 0 = y 0 := ⟨fun h => congrFun h _,fun h => funext fun j => by simpa [Subsingleton.elim j 0] using h⟩
    simp [countableKernelPower,he]
  | succ n ih =>
    change (∑' z, countableKernelPower (lat 1 _) n x z * lat 1 _ z y) =
      ∑' k, countableKernelPower symmetricIntegerWalkKernel n (x 0) k * symmetricIntegerWalkKernel k (y 0)
    simp_rw [ih,atom]
    exact (Equiv.funUnique (Fin 1) ℤ).tsum_eq (fun k => countableKernelPower symmetricIntegerWalkKernel n (x 0) k * symmetricIntegerWalkKernel k (y 0))

theorem polya_lattice_walk_classification (d : ℕ) (hd : 0<d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let hr := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)
    (∀ x y, sourceKernelLeads K x y) ∧
    (d ≤ 2 → ∀ x, kernelGreenPotential K x x = ⊤ ∧ sourceStateRecurrent K hr x) ∧
    (3 ≤ d → ∀ x, kernelGreenPotential K x x < ⊤ ∧ sourceStateTransient K hr x) := by
  intro K hr
  refine ⟨all_leads hd,?_,fun h x => ⟨(lattice_walk_high_dimensional_transience d h x).2,
    (lattice_walk_high_dimensional_transience d h x).1⟩⟩
  intro h x
  rcases (show d=1 ∨ d=2 by omega) with rfl | rfl
  · have hg := (sourceStateRecurrent_iff_green _ _ (x 0)).mp (symmetric_integer_walk_all_recurrent (x 0))
    have eq : kernelGreenPotential K x x = kernelGreenPotential symmetricIntegerWalkKernel (x 0) (x 0) :=
      tsum_congr (fun n => lattice_one_integer_power n x x)
    exact ⟨eq.trans hg,(sourceStateRecurrent_iff_green K hr x).mpr (eq.trans hg)⟩
  · exact (lattice_walk_planar_recurrence x).2

/-- The recurrence and transience alternatives are exact in every dimension. -/
theorem polya_lattice_walk_dimension_iff (d : ℕ) (hd : 0 < d) (x : Fin d → ℤ) :
    let K := fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}
    let hr := fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd a)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure a)
    (sourceStateRecurrent K hr x ↔ d ≤ 2) ∧ (sourceStateTransient K hr x ↔ 3 ≤ d) := by
  intro K hr
  have h := polya_lattice_walk_classification d hd
  have excl := sourceStateTransient_iff_not_recurrent K hr x
  constructor
  · refine ⟨fun hrec => ?_,fun low => (h.2.1 low x).2⟩
    by_contra! high
    exact (excl.mp (h.2.2 high x).2) hrec
  · refine ⟨fun tr => ?_,fun high => (h.2.2 high x).2⟩
    by_contra! low
    exact (excl.mp tr) (h.2.1 (by omega) x).2

/-- From an arbitrary initial distribution, every lattice site is visited
infinitely often in dimensions one and two. In higher dimensions the walk
eventually leaves every finite set on a common full-measure event. -/
theorem polya_lattice_walk_visits_and_escape {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (hd : 0<d) (S : SourceMarkovProcess Ω (Fin d → ℤ))
    (hK : S.transition = fun x y => latticeWalkStepKernel d hd x {y}) :
    (d ≤ 2 → ∀ᵐ ω ∂S.measure, ∀ x, {n : ℕ | S.trajectory ω n = x}.Infinite) ∧
    (3 ≤ d → ∀ᵐ ω ∂S.measure, ∀ F : Finset (Fin d → ℤ), ∀ᶠ n in atTop, S.trajectory ω n ∉ F) := by
  refine ⟨fun low => ?_,fun high => lattice_walk_high_dimensional_escape d high S hK⟩
  apply liouville_original_infinite_visits
  · exact (source_chain_kernel_terminology _ (fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd a) ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure a)) S hK).2.2.1.mpr (polya_lattice_walk_classification d hd).1
  · intro x
    apply (sourceStateRecurrent_iff_actual_return _ _ x).mp
    generalize_proofs hs
    simpa only [hK] using ((polya_lattice_walk_classification d hd).2.1 low x).2

end ProSto.Markov
