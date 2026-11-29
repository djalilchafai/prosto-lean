import ProSto.Markov.SourceLatticeBrownianCLT
import ProSto.Markov.SourceLatticeWalkMarkovChain
import ProSto.Brownian.SourceLevyMarkovInclusion
import Mathlib.Probability.ConditionalExpectation

/-! The simple walk is a vector martingale in the filtration of its full
position history. Both the drift and the conditional expectation are
computed from the actual uniform signed-coordinate steps. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace ProSto.Brownian

private lemma lattice_step_integrable_mean (d : ℕ) (hd : 0<d) :
    let μ := (ProSto.Markov.latticeStepUniformLaw d hd).toMeasure
    Integrable ProSto.Markov.latticeRealStep μ ∧
    (∫ v, ProSto.Markov.latticeRealStep v ∂μ) = 0 := by
  let U := ProSto.Markov.latticeStepUniformLaw d hd
  let f := @ProSto.Markov.latticeRealStep d
  have hs : U.support = (ProSto.Markov.latticeStepDirections d : Set (Fin d → ℤ)) := by
    simp [U,ProSto.Markov.latticeStepUniformLaw]
  have hr := U.restrict_toMeasure_support
  rw [hs] at hr
  have hI : Integrable f U.toMeasure := hr ▸ (IntegrableOn.finset :
    IntegrableOn f (ProSto.Markov.latticeStepDirections d) U.toMeasure)
  refine ⟨hI,?_⟩
  change (∫ v, f v ∂U.toMeasure) = 0
  rw [←hr,setIntegral_finset _ hI.integrableOn]
  have hi : Set.InjOn (@ProSto.Markov.signedCoordinateStep d) (Finset.univ : Finset (Fin d × Bool)) := by
    apply Finset.card_image_iff.mp
    change (ProSto.Markov.latticeStepDirections d).card = _
    simp [ProSto.Markov.latticeStepDirections_card,Nat.mul_comm]
  rw [ProSto.Markov.latticeStepDirections,Finset.sum_image hi,Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  have mem (b : Bool) : ProSto.Markov.signedCoordinateStep (i,b) ∈ ProSto.Markov.latticeStepDirections d :=
    Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩
  have neg : f (ProSto.Markov.signedCoordinateStep (i,false)) =
      -f (ProSto.Markov.signedCoordinateStep (i,true)) := by
    ext j
    by_cases hj : j=i <;> simp [f,ProSto.Markov.latticeRealStep,ProSto.Markov.signedCoordinateStep,hj]
  simp [U,measureReal_def,ProSto.Markov.latticeStepUniformLaw_atom,mem,neg]

/-- The actual partial sums in Euclidean coordinates are martingales in their
natural vector filtration for every deterministic initial position. -/
theorem source_lattice_walk_natural_martingale {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0<d)
    (D : ℕ → Ω → Fin d → ℤ) (hm : ∀ k, Measurable (D k)) (hi : iIndepFun D P)
    (hl : ∀ k, HasLaw (D k) (ProSto.Markov.latticeStepUniformLaw d hd).toMeasure P)
    (x : EuclideanSpace ℝ (Fin d)) :
    let S := fun (n : ℕ) ω => x + ∑ k ∈ Finset.range n, ProSto.Markov.latticeRealStep (D k ω)
    ∃ hmS : ∀ n, StronglyMeasurable (S n), Martingale S (Filtration.natural S hmS) P := by
  intro S
  let Y := fun (k : ℕ) ω => ProSto.Markov.latticeRealStep (D k ω)
  have hEmb : Measurable (@ProSto.Markov.latticeRealStep d) := Measurable.of_discrete
  have hy (k) : Measurable (Y k) := hEmb.comp (hm k)
  have hyi (k) : Integrable (Y k) P :=
    (hl k).integrable_comp (lattice_step_integrable_mean d hd).1
  have hmean (k) : (∫ ω, Y k ω ∂P) = 0 :=
    ((hl k).integral_comp Measurable.of_discrete.aestronglyMeasurable).trans
      (lattice_step_integrable_mean d hd).2
  have hmS (n) : StronglyMeasurable (S n) :=
    (measurable_const.add (Finset.measurable_fun_sum _ fun k _ => hy k)).stronglyMeasurable
  refine ⟨hmS, martingale_of_condExp_sub_eq_zero_nat (Filtration.stronglyAdapted_natural hmS)
    (fun n => (integrable_const x).add (integrable_finsetSum _ fun k _ => hyi k)) ?_⟩
  intro n
  let G := fun k => (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))).comap (Y k)
  let F := Filtration.natural S hmS
  have hs : S (n+1) - S n = Y n := by
    funext ω
    simp [S,Y,Finset.sum_range_succ]
  rw [hs]
  have hI := hi.comp (fun _ => ProSto.Markov.latticeRealStep) (fun _ => Measurable.of_discrete)
  have hind : Indep (G n) (⨆ k ∈ Iio n, G k) P := by
    have h := indep_iSup_of_disjoint (m := G) (fun k => (hy k).comap_le) hI.iIndep
      (S := {n}) (T := Iio n) (by simp)
    simpa using h
  have hle : F n ≤ ⨆ k ∈ Iio n, G k := by
    apply iSup₂_le
    intro k hk
    apply Measurable.comap_le
    exact measurable_const.add (Finset.measurable_fun_sum _ fun j hj =>
      (comap_measurable (Y j)).mono (le_iSup₂_of_le j ((Finset.mem_range.mp hj).trans_le hk) le_rfl) le_rfl)
  have hc := condExp_indep_eq (hy n).comap_le (F.le n) (comap_measurable (Y n)).stronglyMeasurable
    (indep_of_indep_of_le_right hind hle)
  change P[Y n | F n] =ᵐ[P] fun _ => (0 : EuclideanSpace ℝ (Fin d))
  simpa only [hmean] using hc

/-- The same original partial-sum walk realizes both the source Markov
chain and the Euclidean-vector martingale in its natural filtration. -/
theorem source_lattice_walk_markov_and_martingale {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0<d)
    (D : ℕ → Ω → Fin d → ℤ) (hm : ∀ k, Measurable (D k)) (hi : iIndepFun D P)
    (hl : ∀ k, HasLaw (D k) (ProSto.Markov.latticeStepUniformLaw d hd).toMeasure P)
    (x : Fin d → ℤ) :
    let X := fun (n : ℕ) ω => x + ∑ k ∈ Finset.range n, D k ω
    let S := fun n ω => ProSto.Markov.latticeRealStep (X n ω)
    (∃ C : ProSto.Markov.SourceMarkovProcess Ω (Fin d → ℤ), C.measure = P ∧
      C.trajectory = (fun ω n => X n ω) ∧ C.initialLaw = (fun y => P.map (X 0) {y}) ∧
      C.transition =
        (fun y z => ProSto.Markov.latticeWalkStepKernel d hd y {z})) ∧
    ∃ hmS : ∀ n, StronglyMeasurable (S n), Martingale S (Filtration.natural S hmS) P := by
  intro X S
  have hXm (n) : Measurable (X n) := measurable_const.add (Finset.measurable_fun_sum _ fun k _ => hm k)
  have h0 : X 0 = fun _ => x := by funext ω; simp [X]
  have hi0 : IndepFun (X 0) (fun ω k => D k ω) P := h0 ▸ indepFun_const_left _ _
  have hs (n) (ω) : X (n+1) ω = X n ω + D n ω := by simp [X,Finset.sum_range_succ,add_assoc]
  obtain ⟨C,hP,hX,hinit,hK⟩ := ProSto.Markov.latticeWalk_is_source_chain P hd X D hXm hm hi0 hi hl
    (fun n => ae_of_all _ (hs n))
  refine ⟨⟨C,hP,hX,hinit,hK⟩,?_⟩
  have he : S = (fun (n : ℕ) ω => ProSto.Markov.latticeRealStep x +
      ∑ k ∈ Finset.range n, ProSto.Markov.latticeRealStep (D k ω)) := by
    funext n ω
    ext j
    simp [S,X,ProSto.Markov.latticeRealStep,PiLp.add_apply,WithLp.ofLp_sum,
      Finset.sum_apply]
  rw [he]
  exact source_lattice_walk_natural_martingale P hd D hm hi hl _

end ProSto.Brownian
