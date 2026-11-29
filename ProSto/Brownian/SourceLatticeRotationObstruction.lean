import ProSto.Brownian.SourceBrownianRotationLaw
import ProSto.Markov.SourceLatticeBrownianCLT

/-! A proper rotation of the first two coordinate axes distinguishes the
isotropic Brownian law from the uniform signed-axis step of the lattice walk. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace ProSto.Brownian

private def planeMap (n : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin (n+2))) : EuclideanSpace ℝ (Fin (n+2)) :=
  WithLp.toLp 2 (Fin.cons ((3*x 0 - b*x (Fin.succ 0))/5)
    (Fin.cons ((b*x 0 + 3*x (Fin.succ 0))/5) (fun j : Fin n => x j.succ.succ)))

private lemma planeMap_zero (n : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin (n+2))) :
    planeMap n b x 0 = (3*x 0-b*x (Fin.succ 0))/5 := by simp [planeMap]
private lemma planeMap_one (n : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin (n+2))) :
    planeMap n b x (Fin.succ 0) = (b*x 0+3*x (Fin.succ 0))/5 := by simp [planeMap]
private lemma planeMap_tail (n : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin (n+2))) (i : Fin n) :
    planeMap n b x i.succ.succ = x i.succ.succ := by simp [planeMap]

/-- The proper rotation with plane block (3,-4;4,3)/5 and identity on
all the remaining coordinates. -/
def sourceLatticePlaneRotation (n : ℕ) : EuclideanSpace ℝ (Fin (n+2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+2)) where
  toFun := planeMap n 4
  invFun := planeMap n (-4)
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    all_goals simp only [planeMap_zero,planeMap_one,planeMap_tail] <;> ring
  right_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    all_goals simp only [planeMap_zero,planeMap_one,planeMap_tail] <;> ring
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    all_goals simp only [planeMap_zero,planeMap_one,planeMap_tail,PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    all_goals simp only [planeMap_zero,planeMap_one,planeMap_tail,PiLp.smul_apply,
      smul_eq_mul,RingHom.id_apply] <;> ring
  norm_map' x := by
    change ‖planeMap n 4 x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (n+1) => (planeMap n 4 x i.succ)^2),
      Fin.sum_univ_succ (fun i => (x i)^2), Fin.sum_univ_succ (fun i : Fin (n+1) => (x i.succ)^2)]
    simp only [planeMap_zero,planeMap_one,planeMap_tail]
    ring

theorem source_lattice_rotation_coordinates (n : ℕ) (x : EuclideanSpace ℝ (Fin (n+2))) :
    sourceLatticePlaneRotation n x 0 = (3*x 0-4*x (Fin.succ 0))/5 ∧
    sourceLatticePlaneRotation n x (Fin.succ 0) = (4*x 0+3*x (Fin.succ 0))/5 ∧
    (∀ i : Fin n, sourceLatticePlaneRotation n x i.succ.succ = x i.succ.succ) ∧
    (3/5:ℝ)*(3/5)-(-4/5)*(4/5)=1 :=
  ⟨planeMap_zero _ _ _,planeMap_one _ _ _,planeMap_tail _ _ _,by norm_num⟩

theorem source_lattice_rotated_step_law_ne (n : ℕ) :
    let μ := (ProSto.Markov.latticeStepUniformLaw (n+2) (by omega)).toMeasure
    let e := @ProSto.Markov.latticeRealStep (n+2)
    let R := sourceLatticePlaneRotation n
    μ.map (fun x => R (e x)) ≠ μ.map e := by
  intro μ e R
  have hm : Measurable e := .of_discrete
  let A := {x : EuclideanSpace ℝ (Fin (n+2)) | x 0 = 3/5}
  have hA : MeasurableSet A := (show Measurable (fun x : EuclideanSpace ℝ (Fin (n+2)) => x 0) by fun_prop)
    (measurableSet_singleton _)
  have hneg : e ⁻¹' A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    change (x 0 : ℝ) = 3/5 at hx
    have hpos : (0:ℝ) < (x 0:ℝ) := by linarith
    have hlt : (x 0:ℝ) < 1 := by linarith
    have h₁ : 0 < x 0 := by exact_mod_cast hpos
    have h₂ : x 0 < 1 := by exact_mod_cast hlt
    omega
  let v := @ProSto.Markov.signedCoordinateStep (n+2) (0,true)
  have hv : v ∈ ProSto.Markov.latticeStepDirections (n+2) :=
    Finset.mem_image.mpr ⟨(0,true), Finset.mem_univ _,rfl⟩
  have hrot : R (e v) ∈ A := by
    change sourceLatticePlaneRotation n (@ProSto.Markov.latticeRealStep (n+2) v) 0 = _
    rw [(source_lattice_rotation_coordinates n _).1]
    norm_num [ProSto.Markov.latticeRealStep,v,ProSto.Markov.signedCoordinateStep]
  have hpos : 0 < μ {v} := by
    rw [show μ {v} = _ from ProSto.Markov.latticeStepUniformLaw_atom (n+2) (by omega) v, ite_eq_left hv]
    exact ENNReal.inv_pos.mpr (by finiteness)
  intro he
  have h := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (n+2))) => ν A) he
  have hr : Measurable (fun x => R (e x)) := R.continuous.measurable.comp hm
  rw [Measure.map_apply hr hA,Measure.map_apply hm hA,hneg,measure_empty] at h
  exact (ne_of_gt (hpos.trans_le (measure_mono (singleton_subset_iff.mpr hrot)))) h

/-- A full original-space walk cannot have the same law after this rotation:
its first displacement would then have the same law. This covers every
initial distribution allowed by the simple walk. -/
theorem source_lattice_walk_rotation_law_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (n : ℕ) (X : ℕ → Ω → Fin (n+2) → ℤ)
    (h : HasLaw (fun ω => X 1 ω - X 0 ω)
      (ProSto.Markov.latticeStepUniformLaw (n+2) (by omega)).toMeasure P) :
    let e := @ProSto.Markov.latticeRealStep (n+2)
    let R := sourceLatticePlaneRotation n
    ¬ IdentDistrib (fun ω t => R (e (X t ω))) (fun ω t => e (X t ω)) P P := by
  intro e R he
  let D := fun z : ℕ → EuclideanSpace ℝ (Fin (n+2)) => z 1 - z 0
  have hd : Measurable D := (measurable_pi_apply 1).sub (measurable_pi_apply 0)
  have he' := he.comp hd
  have sub (x y : Fin (n+2) → ℤ) : e (x-y) = e x - e y := by
    ext i
    change ((x i-y i : ℤ) : ℝ) = (x i : ℝ) - (y i : ℝ)
    exact Int.cast_sub _ _
  have h1 := (hasLaw_map (P := (ProSto.Markov.latticeStepUniformLaw (n+2) (by omega)).toMeasure)
    (X := fun x => R (e x)) Measurable.of_discrete.aemeasurable).comp h
  have h2 := (hasLaw_map (P := (ProSto.Markov.latticeStepUniformLaw (n+2) (by omega)).toMeasure)
    (X := e) Measurable.of_discrete.aemeasurable).comp h
  apply source_lattice_rotated_step_law_ne n
  rw [← h1.map_eq, ← h2.map_eq]
  simpa only [Function.comp_def, D, sub, map_sub] using he'.map_eq

end ProSto.Brownian
