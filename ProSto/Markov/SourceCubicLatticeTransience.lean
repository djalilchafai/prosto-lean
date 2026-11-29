import ProSto.Markov.CubicWalkRadialEstimate
import ProSto.Markov.StrictSuperharmonicGreen
import ProSto.Markov.ArchivedLatticeCountingAndCemetery

/-! The original six-neighbor walk on ℤ³ in the archived French example,
lines 1903–1905. -/
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private abbrev Cubic := Fin 3 → ℤ
private def K₃ (x y : Cubic) := latticeWalkStepKernel 3 (by decide) x {y}
private def realPoint (x : Cubic) := fun i => (x i : ℝ)
private def V₃ (x : Cubic) := ENNReal.ofReal (cubicPotential (realPoint x))

private theorem shifted_radius (x : Cubic) (i : Fin 3) (b : Bool) :
    cubicRadius (realPoint (x+signedCoordinateStep (i,b))) =
      cubicRadius (realPoint x) + (if b then 1+2*(x i:ℝ) else 1-2*(x i:ℝ)) := by
  fin_cases i <;> cases b <;>
    simp [cubicRadius,realPoint,signedCoordinateStep,Fin.sum_univ_three] <;> ring

private theorem cubic_kernel_average (x : Cubic) (f : Cubic → ℝ≥0∞) :
    (∑' y, K₃ x y * f y) =
      (6:ℝ≥0∞)⁻¹ * ∑ s : Fin 3 × Bool, f (x+signedCoordinateStep s) := by
  classical
  rw [← (Equiv.addLeft x).tsum_eq]
  change (∑' v, K₃ x (x+v) * f (x+v)) = _
  have en (v : Cubic) : K₃ x (x+v) = if v∈latticeStepDirections 3 then (6:ℝ≥0∞)⁻¹ else 0 := by
    simp [K₃,latticeWalkStepKernel_displacement,latticeStepUniformLaw_atom]; norm_num
  simp_rw [en,ite_mul,zero_mul]
  rw [tsum_eq_sum (s:=latticeStepDirections 3) (fun v hv => by simp [hv])]
  have hi : Set.InjOn (@signedCoordinateStep 3) (Finset.univ : Finset (Fin 3 × Bool)) := by
    apply Finset.card_image_iff.mp
    change (latticeStepDirections 3).card = _
    simp [latticeStepDirections_card]
  rw [Finset.mul_sum,←Finset.sum_image (f:=fun v => (6:ℝ≥0∞)⁻¹ * f (x+v)) hi]
  apply Finset.sum_congr rfl
  intro v hv
  simp [hv]

private theorem cubic_superharmonic (x : Cubic) : (∑' y,K₃ x y * V₃ y) < V₃ x := by
  rw [cubic_kernel_average]
  let a := realPoint x
  have hfin (s : Fin 3 × Bool) : V₃ (x+signedCoordinateStep s)≠⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.mpr (fun i _ => hfin i)))
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum (fun i _ => hfin i),Fintype.sum_prod_type]
  have round (s : ℝ) : (ENNReal.ofReal (cubicRadialProfile s)).toReal = cubicRadialProfile s :=
    ENNReal.toReal_ofReal (by unfold cubicRadialProfile; positivity)
  simp only [V₃,cubicPotential,Fintype.sum_bool,shifted_radius,round]
  norm_num only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,Bool.false_eq_true,ite_false,ite_true]
  have h := cubic_potential_neighbors_strict a
  dsimp only [a,realPoint,cubicPotential] at h ⊢
  linarith [h]

private def coordMove (i : Fin 3) (t : ℤ) : Cubic := fun j => if j=i then t else 0
private theorem cubic_edge (x : Cubic) (i : Fin 3) (b : Bool) : sourceKernelLeads K₃ x (x+signedCoordinateStep (i,b)) := by
  refine ⟨1,by decide,?_⟩
  have hm : signedCoordinateStep (i,b) ∈ latticeStepDirections 3 :=
    Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩
  rw [countableKernelPower_one]
  norm_num [K₃,latticeWalkStepKernel_displacement,latticeStepUniformLaw_atom,hm]

private theorem add_coord_edge (x : Cubic) (i : Fin 3) (t : ℤ) (b : Bool) :
    sourceKernelLeads K₃ (x+coordMove i t) (x+coordMove i (t+if b then 1 else -1)) := by
  convert cubic_edge (x+coordMove i t) i b using 1
  funext j
  by_cases h : j=i <;> cases b <;> simp [coordMove,signedCoordinateStep,h,add_assoc]

private theorem cubic_move (x : Cubic) (i : Fin 3) (t : ℤ) : sourceKernelLeads K₃ x (x+coordMove i t) := by
  have zero : coordMove i 0=0 := by ext j; simp [coordMove]
  induction t using Int.induction_on with
  | zero =>
    rw [zero,add_zero]
    have h := sourceKernelLeads_trans K₃ (add_coord_edge x i 0 true) (add_coord_edge x i 1 false)
    simpa [zero] using h
  | succ n ih => exact sourceKernelLeads_trans _ ih (add_coord_edge x i n true)
  | pred n ih => exact sourceKernelLeads_trans _ ih (add_coord_edge x i (-(n:ℤ)) false)

private theorem cubic_irreducible (x y : Cubic) : sourceKernelLeads K₃ x y := by
  let d (i : Fin 3) := y i-x i
  have h := sourceKernelLeads_trans K₃ (cubic_move x 0 (d 0))
    (sourceKernelLeads_trans K₃ (cubic_move _ 1 (d 1)) (cubic_move _ 2 (d 2)))
  convert h using 1
  funext j
  fin_cases j <;> simp [d,coordMove]

theorem archived_cubic_lattice_walk :
    let K := fun x y : Fin 3 → ℤ => latticeWalkStepKernel 3 (by decide) x {y}
    let hr := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel 3 (by decide) x)
      ((latticeWalkStepKernel_markov 3 (by decide)).isProbabilityMeasure x)
    (∀ x y, sourceKernelLeads K x y) ∧ (∀ x, sourceStateTransient K hr x ∧ kernelGreenPotential K x x < ⊤) ∧
      chapterInvariantMeasure K Measure.count ∧ ∀ x : Fin 3 → ℤ, Measure.count {x}=1 := by
  intro K hr
  refine ⟨cubic_irreducible,fun x => ?_,cubic_walk_counting_invariant.1,cubic_walk_counting_invariant.2.1⟩
  have h := (finite_green_of_strict_superharmonic K₃ V₃ (fun _ => ENNReal.ofReal_ne_top) cubic_superharmonic x).lt_top
  exact ⟨(sourceStateTransient_iff_green K hr x).mpr h,h⟩

end ProSto.Markov
