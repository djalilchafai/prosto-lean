import ProSto.Markov.CubicWalkRadialEstimate
import ProSto.Markov.StrictSuperharmonicGreen
import ProSto.Markov.SourceLatticeWalkTransition
import ProSto.Markov.SourceErgodicVisitFrequency
import ProSto.Markov.SourceSetVisitCounts

/-! The three-dimensional strict superharmonic potential gives transience in
all higher dimensions. Steps in the remaining coordinates leave it unchanged. -/
open MeasureTheory Finset Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private def projectedPotential : (k : ℕ) → (Fin (3+k) → ℤ) → ℝ
  | 0, x => cubicPotential (fun i => (x i : ℝ))
  | k+1, x => projectedPotential k (fun i => x i.castSucc)

private theorem projected_pos (k : ℕ) (x : Fin (3+k) → ℤ) : 0 < projectedPotential k x := by
  induction k with
  | zero => exact cubic_potential_pos _
  | succ k ih => exact ih _

private theorem truncate_step {n : ℕ} (x : Fin (n+1) → ℤ) (i : Fin n) (b : Bool) :
    (fun j : Fin n => (x+signedCoordinateStep (i.castSucc,b)) j.castSucc) =
      (fun j : Fin n => x j.castSucc) + signedCoordinateStep (i,b) := by
  ext j
  simp [signedCoordinateStep]

private theorem truncate_last {n : ℕ} (x : Fin (n+1) → ℤ) (b : Bool) :
    (fun j : Fin n => (x+signedCoordinateStep (Fin.last n,b)) j.castSucc) =
      fun j : Fin n => x j.castSucc := by
  ext j
  simp [signedCoordinateStep]

private theorem projected_strict (k : ℕ) (x : Fin (3+k) → ℤ) :
    (∑ i : Fin (3+k), (projectedPotential k (x+signedCoordinateStep (i,true)) +
      projectedPotential k (x+signedCoordinateStep (i,false)))) < (2*(3+k : ℕ) : ℝ)*projectedPotential k x := by
  induction k with
  | zero =>
    let a := fun i : Fin 3 => (x i : ℝ)
    have radius (i : Fin 3) (b : Bool) :
        cubicRadius (fun j => ((x+signedCoordinateStep (i,b)) j : ℝ)) =
          cubicRadius a + (if b then 1+2*a i else 1-2*a i) := by
      fin_cases i <;> cases b <;> simp [cubicRadius,a,signedCoordinateStep,Fin.sum_univ_three] <;> ring
    simp only [projectedPotential,cubicPotential,radius,Bool.false_eq_true,ite_false,ite_true]
    convert cubic_potential_neighbors_strict a using 1 <;> norm_num [cubicPotential,a]
  | succ k ih =>
    erw [Fin.sum_univ_castSucc (n:=3+k) (f:=fun i => projectedPotential (k+1) (x+signedCoordinateStep (i,true)) + projectedPotential (k+1) (x+signedCoordinateStep (i,false)))]
    simp only [projectedPotential,truncate_step,truncate_last]
    have h := ih (fun i => x i.castSucc)
    push_cast at h ⊢
    linarith

theorem lattice_kernel_average (d : ℕ) (hd : 0<d) (x : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' y,latticeWalkStepKernel d hd x {y} * f y) =
      (2*(d : ℝ≥0∞))⁻¹ * ∑ s : Fin d × Bool, f (x+signedCoordinateStep s) := by
  rw [← (Equiv.addLeft x).tsum_eq]
  change (∑' v, latticeWalkStepKernel d hd x {x+v} * f (x+v)) = _
  have en (v : Fin d → ℤ) : latticeWalkStepKernel d hd x {x+v} =
      if v∈latticeStepDirections d then (2*(d : ℝ≥0∞))⁻¹ else 0 := by
    simp [latticeWalkStepKernel_displacement,latticeStepUniformLaw_atom]
  simp_rw [en,ite_mul,zero_mul]
  rw [tsum_eq_sum (s:=latticeStepDirections d) (fun v hv => by simp [hv])]
  have hi : Set.InjOn (@signedCoordinateStep d) (Finset.univ : Finset (Fin d × Bool)) := by
    apply Finset.card_image_iff.mp
    change (latticeStepDirections d).card = _
    simp [latticeStepDirections_card,mul_comm]
  rw [Finset.mul_sum,←Finset.sum_image (f:=fun v => (2*(d:ℝ≥0∞))⁻¹ * f (x+v)) hi]
  apply Finset.sum_congr rfl
  intro v hv
  change v ∈ latticeStepDirections d at hv
  simp [hv]

theorem lattice_walk_high_dimensional_transience (d : ℕ) (hd : 3≤d) :
    let h : 0<d := by omega
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d h x {y}
    let hr := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d h x)
      ((latticeWalkStepKernel_markov d h).isProbabilityMeasure x)
    ∀ x, sourceStateTransient K hr x ∧ kernelGreenPotential K x x < ⊤ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  intro h K hr x
  let d := 3+k
  let V := fun y => ENNReal.ofReal (projectedPotential k y)
  have hden : (0 : ℝ) < 2*(d:ℝ) := by dsimp [d]; positivity
  have hs (y : Fin (3+k) → ℤ) : (∑' z,K y z*V z) < V y := by
    rw [show (∑' z,K y z*V z) = _ from lattice_kernel_average (3+k) h y V]
    have hf (s : Fin (3+k) × Bool) : V (y+signedCoordinateStep s) ≠ ⊤ := ENNReal.ofReal_ne_top
    have denf : (2*((3+k : ℕ):ℝ≥0∞))⁻¹ ≠ ⊤ := by simp
    apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top denf (ENNReal.sum_ne_top.mpr (fun i _ => hf i))) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ => hf i),Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,V,ENNReal.toReal_ofReal (projected_pos _ _).le]
    have e := projected_strict k y
    convert (inv_mul_lt_iff₀ hden).mpr _ using 1
    simpa [d] using e
  have hg := (finite_green_of_strict_superharmonic K V (fun _ => ENNReal.ofReal_ne_top) hs x).lt_top
  exact ⟨(sourceStateTransient_iff_green K hr x).mpr hg,hg⟩

/-- Every finite set is eventually left on one full-measure set, for any
initial law on the original sample space. -/
theorem lattice_walk_high_dimensional_escape {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (hd : 3 ≤ d) (S : SourceMarkovProcess Ω (Fin d → ℤ))
    (hK : S.transition = fun x y => latticeWalkStepKernel d (by omega) x {y}) :
    ∀ᵐ ω ∂S.measure, ∀ F : Finset (Fin d → ℤ), ∀ᶠ n in atTop, S.trajectory ω n ∉ F := by
  have h (x : Fin d → ℤ) : ∀ᵐ ω ∂S.measure, pathVisitCount x (S.trajectory ω) < ⊤ := by
    have ht : sourceStateTransient S.transition S.transition_row_sum x := by
      generalize_proofs hr
      subst_vars
      simpa only [hK] using (lattice_walk_high_dimensional_transience d hd x).1
    exact ((ergodic_transient_frequency_proof S x ht).2.2).mono fun _ hh => hh.1
  filter_upwards [ae_all_iff.mpr h] with ω hw F
  have hev (x : Fin d → ℤ) : ∀ᶠ n in atTop, S.trajectory ω n ≠ x := by
    have hfin : {n | S.trajectory ω n = x}.Finite := by
      by_contra hi
      have hinf := (Set.encard_eq_top_iff.mpr hi)
      have ht := (setVisitCount_singleton (S.trajectory ω) x).2.2.2
      have eq : setVisitCountFrom {x} 0 (S.trajectory ω) = ⊤ := by
        simpa [setVisitCountFrom] using hinf
      rw [eq] at ht
      exact (hw x).ne (by simpa using ht.symm)
    simpa [Nat.cofinite_eq_atTop] using hfin.eventually_cofinite_notMem
  filter_upwards [(Filter.eventually_all_finset F).mpr (fun x _ => hev x)] with n hh hn
  exact hh _ hn rfl

end ProSto.Markov
