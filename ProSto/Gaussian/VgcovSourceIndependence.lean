import ProSto.Gaussian.VgcovCoordinateBlocks
import ProSto.Gaussian.AffineCanonicalLaw

/-! Literal covariance entries and centered L² orthogonality in `vgcov`,
ch-gaussiennes.tex:163–215. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Gaussian

theorem canonicalGaussian_coordinate_covariance
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} (X : Ω → EuclideanSpace ℝ n)
    (m : EuclideanSpace ℝ n) (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (hLaw : HasLaw X (multivariateGaussian m K) P) (i j : n) :
    covariance (fun ω => X ω i) (fun ω => X ω j) P = K i j := by
  calc
    _ = covariance (fun x : EuclideanSpace ℝ n => x i)
        (fun x : EuclideanSpace ℝ n => x j) (P.map X) :=
      (covariance_map (by fun_prop) (by fun_prop) hLaw.aemeasurable).symm
    _ = K i j := by rw [hLaw.map_eq]; exact covariance_eval_multivariateGaussian hK i j

theorem canonicalGaussian_coordinate_gaussian
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {P : Measure Ω} (X : Ω → EuclideanSpace ℝ n) (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω i => X ω i) P := by
  let C : EuclideanSpace ℝ n →L[ℝ] (n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap.toContinuousLinearMap
  exact hX.map C

/-- Source(ii): mutual independence, pairwise independence and the literal
entrywise diagonal condition on the canonical covariance matrix. -/
theorem vgcov_source_coordinate_equivalences
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} (X : Ω → EuclideanSpace ℝ n)
    (m : EuclideanSpace ℝ n) (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (hLaw : HasLaw X (multivariateGaussian m K) P) :
    (iIndepFun (fun i ω => X ω i) P ↔
      ∀ i j, i ≠ j → IndepFun (fun ω => X ω i) (fun ω => X ω j) P) ∧
    ((∀ i j, i ≠ j → IndepFun (fun ω => X ω i) (fun ω => X ω j) P) ↔
      ∀ i j, i ≠ j → K i j = 0) ∧
    (iIndepFun (fun i ω => X ω i) P ↔ ∀ i j, i ≠ j → K i j = 0) := by
  have h := vgcov_real_coordinates (canonicalGaussian_coordinate_gaussian X hLaw.hasGaussianLaw)
  simpa only [canonicalGaussian_coordinate_covariance X m K hK hLaw] using h

/-- Source grouped-subvector equivalence, with the cross-block entries of K.
No extra disjointness or nonemptiness is needed for this stronger formulation. -/
theorem vgcov_source_block_equivalence
    {Ω n r : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {κ : r → Type*} [∀ i, Fintype (κ i)]
    {P : Measure Ω} (X : Ω → EuclideanSpace ℝ n)
    (m : EuclideanSpace ℝ n) (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (hLaw : HasLaw X (multivariateGaussian m K) P) (coordinate : ∀ i, κ i → n) :
    iIndepFun (fun i ω k => X ω (coordinate i k)) P ↔
      ∀ i j, i ≠ j → ∀ k l, K (coordinate i k) (coordinate j l) = 0 := by
  have h := vgcov_coordinate_blocks coordinate (fun i ω => X ω i)
    (canonicalGaussian_coordinate_gaussian X hLaw.hasGaussianLaw)
  simpa only [canonicalGaussian_coordinate_covariance X m K hK hLaw] using h

/-- Characteristic-function block argument in the conventional pair notation. -/
theorem gaussian_pair_indep_iff_coordinate_covariance_zero
    {Ω : Type*} {α β : Type} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {P : Measure Ω} (X : Ω → α → ℝ) (Y : Ω → β → ℝ)
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P) :
    IndepFun X Y P ↔ ∀ i j, covariance (fun ω => X ω i) (fun ω => Y ω j) P = 0 := by
  classical
  have hprob := hXY.isProbabilityMeasure
  let L : ((α → ℝ) × (β → ℝ)) →ₗ[ℝ] (Sum α β → ℝ) := {
    toFun := fun z => Sum.elim z.1 z.2
    map_add' := by intro x y; ext s; cases s <;> rfl
    map_smul' := by intro a x; ext s; cases s <;> rfl }
  have hConcat : HasGaussianLaw (fun ω s => Sum.elim (X ω) (Y ω) s) P :=
    hXY.map L.toContinuousLinearMap
  let κ : Fin 2 → Type := Fin.cases α (fun _ => β)
  let : ∀ i : Fin 2, Fintype (κ i) :=
    Fin.cases (inferInstance : Fintype α) (fun _ => (inferInstance : Fintype β))
  let coordinate : ∀ i : Fin 2, κ i → Sum α β := Fin.cases Sum.inl (fun _ => Sum.inr)
  constructor
  · intro h i j
    exact covariance_eq_zero_of_independent
      (h.comp (by fun_prop : Measurable (fun x : α → ℝ => x i))
        (by fun_prop : Measurable (fun y : β → ℝ => y j)))
      (hXY.fst.eval i).memLp_two (hXY.snd.eval j).memLp_two
  · intro h
    have hb : iIndepFun (fun i ω k => Sum.elim (X ω) (Y ω) (coordinate i k)) P := by
      apply (vgcov_coordinate_blocks coordinate (fun s ω => Sum.elim (X ω) (Y ω) s) hConcat).mpr
      intro i j hij k l
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h k l
      · change covariance (fun ω => Y ω k) (fun ω => X ω l) P = 0
        rw [covariance_comm]
        exact h l k
      · exact (hij rfl).elim
    exact hb.indepFun (show (0 : Fin 2) ≠ 1 by decide)

theorem real_L2_inner_toLp_eq_integral_product
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f g : Ω → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    @inner ℝ _ _ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfw hgw
  rw [hfw, hgw]
  simp [RCLike.inner_apply, mul_comm]

/-- Source(iii) in conventional pair notation and the actual real L² inner
product. Centeredness is assumed only for the two vector means. -/
theorem vgcov_source_centered_pair_L2_orthogonality
    {Ω : Type*} {α β : Type} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {P : Measure Ω} (X : Ω → α → ℝ) (Y : Ω → β → ℝ)
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hMeanX : (∫ ω, X ω ∂P) = 0) (hMeanY : (∫ ω, Y ω ∂P) = 0) :
    IndepFun X Y P ↔ ∀ i j,
      @inner ℝ _ _ ((hXY.fst.eval i).memLp_two.toLp (fun ω => X ω i))
        ((hXY.snd.eval j).memLp_two.toLp (fun ω => Y ω j)) = 0 := by
  have hprob := hXY.isProbabilityMeasure
  have hEX (i : α) : (∫ ω, X ω i ∂P) = 0 := by
    have h := (ContinuousLinearMap.proj i : (α → ℝ) →L[ℝ] ℝ).integral_comp_comm hXY.fst.integrable
    simpa only [ContinuousLinearMap.proj_apply, hMeanX, Pi.zero_apply] using h
  have hEY (j : β) : (∫ ω, Y ω j ∂P) = 0 := by
    have h := (ContinuousLinearMap.proj j : (β → ℝ) →L[ℝ] ℝ).integral_comp_comm hXY.snd.integrable
    simpa only [ContinuousLinearMap.proj_apply, hMeanY, Pi.zero_apply] using h
  rw [gaussian_pair_indep_iff_coordinate_covariance_zero X Y hXY]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [real_L2_inner_toLp_eq_integral_product]
  rw [covariance_eq_sub (hXY.fst.eval i).memLp_two (hXY.snd.eval j).memLp_two,
    hEX i, hEY j, zero_mul, sub_zero]
  rfl

end ProSto.Gaussian
