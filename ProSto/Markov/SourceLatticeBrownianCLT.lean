import ProSto.Markov.SourceLatticeWalkUniformIncrements
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.CramerWold
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Diffusive scaling of the simple integer-lattice walk, French Markov
lines 1457–1458. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace ProSto.Markov

private lemma lattice_law_memLp {d : ℕ} (hd : 0 < d) (f : (Fin d → ℤ) → ℝ) :
    MemLp f 2 (latticeStepUniformLaw d hd).toMeasure := by
  let U := latticeStepUniformLaw d hd
  have hs : U.support = (latticeStepDirections d : Set (Fin d → ℤ)) := by
    simp [U,latticeStepUniformLaw]
  obtain ⟨C,hC⟩ := ((latticeStepDirections d).finite_toSet.image (fun x => ‖f x‖)).bddAbove
  have hres := U.restrict_toMeasure_support
  rw [hs] at hres
  rw [← hres]
  apply MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) C
  filter_upwards [ae_restrict_mem (μ:=U.toMeasure) (latticeStepDirections d).measurableSet] with v hv
  exact hC ⟨v,hv,rfl⟩

private lemma lattice_law_integral {d : ℕ} (hd : 0 < d) (f : (Fin d → ℤ) → ℝ) :
    ∫ v, f v ∂(latticeStepUniformLaw d hd).toMeasure =
      (2*(d:ℝ))⁻¹ * ∑ s : Fin d × Bool, f (signedCoordinateStep s) := by
  let U := latticeStepUniformLaw d hd
  have hs : U.support = (latticeStepDirections d : Set (Fin d → ℤ)) := by simp [U,latticeStepUniformLaw]
  have hres := U.restrict_toMeasure_support
  rw [hs] at hres
  change ∫ v, f v ∂U.toMeasure = _
  rw [← hres,setIntegral_finset _ ((lattice_law_memLp hd f).integrable (by norm_num)).integrableOn]
  have hi : Set.InjOn (@signedCoordinateStep d) (Finset.univ : Finset (Fin d × Bool)) := by
    apply Finset.card_image_iff.mp
    change (latticeStepDirections d).card = _
    simp [latticeStepDirections_card,Nat.mul_comm]
  rw [Finset.mul_sum,latticeStepDirections,Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro s hs
  have hm : signedCoordinateStep s ∈ latticeStepDirections d :=
    Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
  simp [measureReal_def,latticeStepUniformLaw_atom,hm]

/-- Integer increments in Euclidean coordinates. -/
def latticeRealStep {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

private lemma signed_real_step {d : ℕ} (i : Fin d) (b : Bool) :
    latticeRealStep (signedCoordinateStep (i,b)) =
      EuclideanSpace.single i (if b then (1:ℝ) else -1) := by
  ext j
  by_cases h : j=i <;> cases b <;> simp [latticeRealStep,signedCoordinateStep,h]

/-- At time n the lattice walk displacement scaled by √d/√n converges to
the standard d-dimensional Gaussian, the time-one Brownian law. The iid
uniform signed increments are specified on the original probability space. -/
theorem lattice_walk_brownian_clt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (U : ℕ → Ω → Fin d → ℤ)
    (hi : iIndepFun U P) (hU : ∀ n, HasLaw (U n) (latticeStepUniformLaw d hd).toMeasure P) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹ •
      (∑ k ∈ Finset.range n, Real.sqrt (d:ℝ) • latticeRealStep (U k ω))) atTop
      id (fun _ => P) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let Q := stdGaussian (EuclideanSpace ℝ (Fin d))
  let V := fun v : Fin d → ℤ => Real.sqrt (d:ℝ) • latticeRealStep v
  have hm : Measurable V := Measurable.of_discrete
  refine MeasureTheory.TendstoInDistribution.of_inner measurable_id.aemeasurable ?_ ?_
  · intro n
    exact (Finset.aemeasurable_fun_sum _ (fun i _ => hm.comp_aemeasurable (hU i).aemeasurable)).const_smul ((Real.sqrt (n:ℝ))⁻¹)
  intro t
  let p := fun v : Fin d → ℤ => inner ℝ (V v) t
  let X := fun n ω => p (U n ω)
  have hp : Measurable p := Measurable.of_discrete
  have hsign (i : Fin d) (b : Bool) : p (signedCoordinateStep (i,b)) =
      Real.sqrt (d:ℝ) * ((if b then 1 else -1) * t i) := by
    simp [p,V,signed_real_step,real_inner_smul_left,EuclideanSpace.inner_single_left]
  have hmean : (∫ ω, X 0 ω ∂P) = 0 := by
    rw [show (∫ ω, X 0 ω ∂P) = _ from (hU 0).integral_comp hp.aestronglyMeasurable,
      lattice_law_integral, Fintype.sum_prod_type]
    simp [hsign]
  have hv : Var[X 0; P] = ‖t‖^2 := by
    have hmX : AEMeasurable (X 0) P := hp.comp_aemeasurable (hU 0).aemeasurable
    rw [variance_eq_integral hmX,hmean]
    simp only [sub_zero]
    rw [show (∫ ω, (X 0 ω)^2 ∂P) = _ from
      (hU 0).integral_comp (hp.pow_const 2).aestronglyMeasurable,lattice_law_integral,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,hsign,Bool.false_eq_true,ite_false,ite_true,
      neg_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d),one_pow,one_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,EuclideanSpace.real_norm_sq_eq]
    field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
    ring
  let L := innerSL ℝ t
  have hY : HasLaw (fun z : EuclideanSpace ℝ (Fin d) => inner ℝ z t)
      (gaussianReal 0 Var[X 0; P].toNNReal) Q := by
    have h : HasLaw L (gaussianReal 0 (‖t‖^2).toNNReal) Q := by
      refine ⟨L.continuous.aemeasurable,?_⟩
      rw [IsGaussian.map_eq_gaussianReal L,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
      simp [L]
    rw [hv]
    convert h using 1
    funext z
    exact real_inner_comm _ _
  have hconv := tendstoInDistribution_inv_sqrt_mul_sum_sub hY
    ((hU 0).memLp_comp (lattice_law_memLp hd p)) (hi.comp (fun _ => p) (fun _ => hp))
    (fun n => ((hU n).identDistrib (hU 0)).comp hp)
  change TendstoInDistribution (fun (n:ℕ) ω => (Real.sqrt (n:ℝ))⁻¹ *
    (∑ k ∈ Finset.range n, X k ω - (n:ℝ) * ∫ ω, X 0 ω ∂P)) atTop _ _ _ at hconv
  rw [hmean] at hconv
  simpa only [mul_zero,sub_zero,X,p,V,real_inner_smul_left,sum_inner,id_eq] using hconv

/-- The displacement of an original walk converges to the actual time-one
value of a Brownian vector, on any space carrying its independent components. -/
theorem lattice_walk_displacement_brownian_endpoint {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {d : ℕ} (hd : 0 < d)
    (U X : ℕ → Ω → Fin d → ℤ) (hi : iIndepFun U P)
    (hU : ∀ n, HasLaw (U n) (latticeStepUniformLaw d hd).toMeasure P)
    (hstep : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + U n ω)
    (B : Fin d → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) Q)
    (hBI : iIndepFun (fun i => B i 1) Q) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt (d:ℝ) / Real.sqrt (n:ℝ)) •
      latticeRealStep (X n ω - X 0 ω)) atTop (fun ω => WithLp.toLp 2 (fun i => B i 1 ω))
      (fun _ => P) Q := by
  let W := fun ω => WithLp.toLp 2 (fun i => B i 1 ω)
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hraw := hBI.hasLaw_pi (μ := fun _ => gaussianReal 0 1)
    (fun i => (hB i).toIsPreBrownianReal.hasLaw_eval 1)
  have ht : HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      γ (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hW : HasLaw W γ Q := ht.comp hraw
  have h := lattice_walk_brownian_clt P hd U hi hU
  have hh : TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹ •
      (∑ k ∈ Finset.range n, Real.sqrt (d:ℝ) • latticeRealStep (U k ω))) atTop W (fun _ => P) Q := by
    refine ⟨h.forall_aemeasurable,hW.aemeasurable,?_⟩
    convert h.tendsto using 1
    congr 1
    exact Subtype.ext (hW.map_eq.trans Measure.map_id.symm)
  apply hh.congr _ (Filter.EventuallyEq.rfl)
  intro n
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  have he (k : ℕ) : X k ω - X 0 ω = ∑ j ∈ Finset.range k, U j ω := by
    induction k with
    | zero => simp
    | succ k ih => rw [hω,Finset.sum_range_succ,← ih]; abel
  rw [he,← Finset.smul_sum,smul_smul,div_eq_inv_mul]
  congr 1
  ext i
  simp [latticeRealStep]

end ProSto.Markov
