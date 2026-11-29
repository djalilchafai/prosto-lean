import ProSto.Gaussian.VgcovIndependence

/-!
# Coordinate blocks in `vgcov`

Source: `ch-gaussiennes.tex`, theorem `vgcov` (ii)–(iii), lines 175–179.
The source selects disjoint finite sets of coordinates and groups each set
into a subvector. Here a finite family of coordinate maps describes those
subsets explicitly; the theorem actually applies even if the maps overlap.
The proof follows the source block argument: group the selected coordinates,
then use joint Gaussianity and vanishing cross-covariances for independence;
the converse follows from independence and square integrability.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

variable {Ω α ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The continuous linear map that selects coordinates and groups them into
blocks. -/
private noncomputable def coordinateBlockMap
    [Fintype α] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (coordinate : ∀ i, κ i → α) :
    (α → ℝ) →L[ℝ] (Π i, κ i → ℝ) := by
  let f : (α → ℝ) →ₗ[ℝ] (Π i, κ i → ℝ) := {
    toFun := fun x i k ↦ x (coordinate i k)
    map_add' := by intro x y; ext i k; rfl
    map_smul' := by intro c x; ext i k; rfl }
  exact f.toContinuousLinearMap

/-- A jointly Gaussian finite coordinate family has independent block
subvectors exactly when every scalar cross-covariance between distinct blocks
vanishes. The source's pairwise-disjoint nonempty coordinate subsets are a
special case, represented by the maps `coordinate i`.

The covariance condition is the entrywise meaning of the source's zero
cross-covariance blocks `K_{I_i,I_j}=0`. -/
theorem vgcov_coordinate_blocks
    [Fintype α] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (coordinate : ∀ i, κ i → α) (X : α → Ω → ℝ)
    (hX : HasGaussianLaw (fun ω a ↦ X a ω) P) :
    iIndepFun (fun i ω k ↦ X (coordinate i k) ω) P ↔
      ∀ i j, i ≠ j → ∀ k l,
        covariance (X (coordinate i k)) (X (coordinate j l)) P = 0 := by
  classical
  let select := coordinateBlockMap coordinate
  haveI : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hBlocks : HasGaussianLaw (fun ω i k ↦ X (coordinate i k) ω) P := by
    have hmap := hX.map select
    change HasGaussianLaw (select ∘ (fun ω a ↦ X a ω)) P
    simpa [select, coordinateBlockMap] using hmap
  constructor
  · intro hIndep i j hij k l
    have hBlockIndep :
        IndepFun (fun ω k ↦ X (coordinate i k) ω)
          (fun ω l ↦ X (coordinate j l) ω) P := hIndep.indepFun hij
    have hScalarIndep :
        IndepFun (fun ω ↦ X (coordinate i k) ω)
          (fun ω ↦ X (coordinate j l) ω) P :=
      hBlockIndep.comp (φ := fun b : κ i → ℝ ↦ b k)
        (ψ := fun b : κ j → ℝ ↦ b l) (by fun_prop) (by fun_prop)
    exact covariance_eq_zero_of_independent hScalarIndep
      (hX.eval (coordinate i k)).memLp_two
      (hX.eval (coordinate j l)).memLp_two
  · intro hCov
    apply jointGaussian_iIndep_of_diagonalCovariance hBlocks
    intro i j hij L₁ L₂
    let U : κ i → Ω → ℝ := fun k ω ↦ X (coordinate i k) ω
    let V : κ j → Ω → ℝ := fun l ω ↦ X (coordinate j l) ω
    have hL₁ (ω : Ω) :
        L₁ (fun k ↦ U k ω) =
          ∑ k, L₁ (Pi.single k (1 : ℝ)) * U k ω := by
      calc
        L₁ (fun k ↦ U k ω) = L₁ (∑ k, Pi.single k (U k ω)) := by
          congr 1
          exact (LinearMap.sum_single_apply (fun _ : κ i ↦ ℝ) (fun k ↦ U k ω)).symm
        _ = ∑ k, L₁ (Pi.single k (U k ω)) := map_sum L₁ _ _
        _ = ∑ k, L₁ ((U k ω) • Pi.single k (1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          congr 1
          ext q
          by_cases hq : q = k <;> simp [hq, smul_eq_mul]
        _ = ∑ k, (U k ω) * L₁ (Pi.single k (1 : ℝ)) := by
          simp [map_smul, smul_eq_mul]
        _ = ∑ k, L₁ (Pi.single k (1 : ℝ)) * U k ω := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
    have hL₂ (ω : Ω) :
        L₂ (fun l ↦ V l ω) =
          ∑ l, L₂ (Pi.single l (1 : ℝ)) * V l ω := by
      calc
        L₂ (fun l ↦ V l ω) = L₂ (∑ l, Pi.single l (V l ω)) := by
          congr 1
          exact (LinearMap.sum_single_apply (fun _ : κ j ↦ ℝ) (fun l ↦ V l ω)).symm
        _ = ∑ l, L₂ (Pi.single l (V l ω)) := map_sum L₂ _ _
        _ = ∑ l, L₂ ((V l ω) • Pi.single l (1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro l hl
          congr 1
          ext q
          by_cases hq : q = l <;> simp [hq, smul_eq_mul]
        _ = ∑ l, (V l ω) * L₂ (Pi.single l (1 : ℝ)) := by
          simp [map_smul, smul_eq_mul]
        _ = ∑ l, L₂ (Pi.single l (1 : ℝ)) * V l ω := by
          apply Finset.sum_congr rfl
          intro l hl
          ring
    rw [show (fun ω ↦ L₁ (fun k ↦ U k ω)) =
          fun ω ↦ ∑ k, L₁ (Pi.single k (1 : ℝ)) * U k ω from by
            funext ω; exact hL₁ ω,
      show (fun ω ↦ L₂ (fun l ↦ V l ω)) =
          fun ω ↦ ∑ l, L₂ (Pi.single l (1 : ℝ)) * V l ω from by
            funext ω; exact hL₂ ω]
    rw [covariance_fun_sum_fun_sum
      (fun k ↦ (hX.eval (coordinate i k)).memLp_two.const_mul _)
      (fun l ↦ (hX.eval (coordinate j l)).memLp_two.const_mul _)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    simp_rw [hCov i j hij]
    simp

end ProSto.Gaussian
