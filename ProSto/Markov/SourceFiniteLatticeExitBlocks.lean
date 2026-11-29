import ProSto.Markov.SourceFiniteLatticeBoundary
import ProSto.Markov.SourceLatticeWalkMarkovChain
import ProSto.Markov.DirichletSourceFirstStepLaw
import Mathlib.Probability.BorelCantelli

/-! The fixed-block argument for almost-sure exit of a finite lattice
domain, French Markov lines 1441–1446. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem constant_block_occurs {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure V) [IsProbabilityMeasure ν] (U : ℕ → Ω → V)
    (hm : ∀ i, Measurable (U i)) (hi : iIndepFun U P) (hl : ∀ i, HasLaw (U i) ν P)
    (N : ℕ) (hN : 0 < N) (v : V) (hv : ν {v} ≠ 0) :
    ∀ᵐ ω ∂P, ∃ k, ∀ j : Fin N, U (N*k+j.val) ω = v := by
  let idx := fun a : (k : ℕ) × Fin N => N*a.1+a.2.val
  have hinj : Function.Injective idx := by
    rintro ⟨k,i⟩ ⟨l,j⟩ he
    change N*k+i.val = N*l+j.val at he
    have hkl := congrArg (· / N) he
    simp only [Nat.mul_add_div hN,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt,Nat.add_zero] at hkl
    subst l
    have hij : i=j := Fin.ext (Nat.add_left_cancel he)
    subst j
    rfl
  let W := fun ω k (j : Fin N) => U (N*k+j.val) ω
  let Q := Measure.infinitePi (fun _ : Fin N => ν)
  have hraw := (hi.precomp hinj).hasLaw_infinitePi (fun a => hl (idx a))
    (by exact (Measurable.of_eval (fun a => hm (idx a))).aemeasurable)
  have hW : HasLaw W (Measure.infinitePi (fun _ : ℕ => Q)) P := by
    refine ⟨(Measurable.of_eval fun k => Measurable.of_eval fun j : Fin N => hm (N*k+j.val)).aemeasurable,?_⟩
    change P.map ((MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin N) => V)) ∘
      (fun ω (a : (k : ℕ) × Fin N) => U (idx a) ω)) = _
    rw [← Measure.map_map (by fun_prop) (Measurable.of_eval (fun a => hm (idx a))),hraw.map_eq]
    exact Measure.infinitePi_map_piCurry (fun (_ : ℕ) (_ : Fin N) => ν)
  have hw (k : ℕ) : HasLaw (fun ω => W ω k) Q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) k).hasLaw.comp hW
  have wi : iIndepFun (fun k ω => W ω k) P := (iIndepFun_iff_hasLaw_Pi_infinitePi hw hW.aemeasurable).mpr hW
  let b : Fin N → V := fun _ => v
  let A := fun k => (fun ω => W ω k) ⁻¹' {b}
  have hme (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_singleton b).preimage (Measurable.of_eval fun j : Fin N => hm (N*k+j.val))
  have hA : iIndepSet A P := (iIndepSet_iff_meas_biInter hme).mpr
    (fun s => wi.measure_inter_preimage_eq_mul s (sets := fun _ => {b}) (fun _ _ => measurableSet_singleton _))
  have hp (k : ℕ) : P (A k) = (ν {v})^N := by
    change P ((fun ω => W ω k) ⁻¹' {b}) = _
    rw [← Measure.map_apply_of_aemeasurable (hw k).aemeasurable (measurableSet_singleton b),(hw k).map_eq]
    simp [Q,Measure.infinitePi_eq_pi,Measure.pi_singleton,b]
  have hsum : (∑' k, P (A k)) = ⊤ := by
    simp_rw [hp]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _ hv)
  have hb := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hme)).mpr
    (measure_limsup_eq_one hme hA hsum)
  filter_upwards [hb] with ω hω
  obtain ⟨k,hk⟩ := (mem_limsup_iff_frequently_mem.mp hω).exists
  exact ⟨k,fun j => congrFun (show W ω k = b from hk) j⟩


/-- The length is fixed before sampling and larger than every ℓ¹-distance
in the finite domain. A run of positive first-coordinate steps of that length
forces the walk out. The actual point-start law therefore hits the outer
boundary almost surely from every point in the closure. -/
theorem lattice_walk_finite_domain_exit_blocks {d : ℕ} (hd : 0 < d)
    (D : Set (Fin d → ℤ)) (hD : D.Finite) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let B := sourceOuterBoundary K D
    let hK := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)
    ∃ N : ℕ, 0 < N ∧ (∀ a ∈ D, ∀ b ∈ D, ∑ i, (a i - b i).natAbs < N) ∧
      B.Finite ∧ (D ∪ B).Finite ∧
      ∀ x ∈ D ∪ B, homogeneousMarkovPathMeasure K hK x {ω | sourcePathFirstHit B ω < ⊤} = 1 := by
  classical
  let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
  let hK := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
    ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)
  let B := sourceOuterBoundary K D
  let dist₁ := fun p : (Fin d → ℤ) × (Fin d → ℤ) => ∑ i, (p.1 i - p.2 i).natAbs
  obtain ⟨M,hM⟩ := ((hD.prod hD).image dist₁).bddAbove
  let N := M+1
  have hdiam (a) (ha : a ∈ D) (b) (hb : b ∈ D) : dist₁ (a,b) < N :=
    Nat.lt_succ_of_le (hM ⟨(a,b),⟨ha,hb⟩,rfl⟩)
  obtain ⟨hB,hCl⟩ := (lattice_walk_outer_boundary hd D).2 hD
  refine ⟨N,Nat.succ_pos _,hdiam,hB,hCl,?_⟩
  intro x hx
  let U := (latticeStepUniformLaw d hd).toMeasure
  let P := Measure.infinitePi (fun _ : ℕ => U)
  let Z := fun (n : ℕ) (w : ℕ → Fin d → ℤ) => w n
  let X := fun (n : ℕ) (w : ℕ → Fin d → ℤ) => x + ∑ j ∈ Finset.range n, w j
  have hZ (n : ℕ) : HasLaw (Z n) U P := (measurePreserving_eval_infinitePi (fun _ : ℕ => U) n).hasLaw
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ : ℕ => id) (fun _ => measurable_id)
  have hzero : X 0 = fun _ => x := by funext w; simp [X]
  have hstep n w : X (n+1) w = X n w + Z n w := by simp [X,Z,Finset.sum_range_succ,add_assoc]
  have hX (n : ℕ) : Measurable (X n) := by dsimp [X]; fun_prop
  obtain ⟨S,hP,hTraj,hInit,hTrans⟩ := latticeWalk_is_source_chain P hd X Z hX (fun n => measurable_pi_apply n)
    (hzero ▸ indepFun_const_left _ _) hi hZ (fun n => ae_of_all _ (hstep n))
  have hν : S.initialLaw = constructCmPointInitialLaw x := by
    rw [hInit,hzero,Measure.map_const]
    funext y
    simp [constructCmPointInitialLaw,Measure.dirac_apply' _ (measurableSet_singleton y),Set.indicator_apply,eq_comm]
  have hlaw := sourceMarkovProcess_map_eq_homogeneousMarkovPathMeasure S K hK x hν hTrans
  let i : Fin d := ⟨0,hd⟩
  let v := signedCoordinateStep (i,true)
  have hv : U {v} ≠ 0 := by
    have hs : v ∈ latticeStepDirections d := Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,rfl⟩
    simp [U,latticeStepUniformLaw_atom,hs,ENNReal.mul_ne_top]
  have hblock := constant_block_occurs P U Z (fun n => measurable_pi_apply n) hi hZ N (Nat.succ_pos _) v hv
  have hedge := sourceMarkovProcess_positive_edges_ae S
  rw [hP,hTraj,hTrans] at hedge
  have he : ∀ᵐ w ∂P, sourcePathFirstHit B (fun n => X n w) < ⊤ := by
    filter_upwards [hblock,hedge] with w ⟨k,hk⟩ hw
    apply lt_top_iff_ne_top.mpr
    intro ht
    have hall (j : ℕ) : X j w ∈ D := sourcePath_before_outerBoundary (K := K) (D := D)
      (fun n => X n w) (by rw [hzero]; exact hx) hw j (by rw [ht]; exact WithTop.coe_lt_top _)
    have hrun (m : ℕ) (hm : m ≤ N) : X (N*k+m) w i = X (N*k) w i + m := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hh := congrFun (hstep (N*k+m) w) i
        change X (N*k+m+1) w i = X (N*k+m) w i + Z (N*k+m) w i at hh
        have hvm := congrFun (hk ⟨m,by omega⟩) i
        change Z (N*k+m) w i = v i at hvm
        have hv1 : v i = 1 := by simp [v,signedCoordinateStep]
        rw [hvm,hv1,ih (by omega)] at hh
        simpa only [Nat.cast_succ,Nat.add_succ,add_assoc] using hh
    have hs := hrun N le_rfl
    have hdif : (X (N*k+N) w i - X (N*k) w i).natAbs = N := by rw [hs]; simp
    have hle := Finset.single_le_sum (f := fun j : Fin d => (X (N*k+N) w j - X (N*k) w j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (not_lt_of_ge (hdif ▸ hle)) (hdiam _ (hall _) _ (hall _))
  have hm : MeasurableSet {ω : ℕ → Fin d → ℤ | sourcePathFirstHit B ω < ⊤} := by
    have hset : {ω : ℕ → Fin d → ℤ | sourcePathFirstHit B ω < ⊤} =
        ⋃ n : ℕ, (fun ω : ℕ → Fin d → ℤ => ω n) ⁻¹' B := by
      ext ω; simp [lt_top_iff_ne_top,sourcePathFirstHit_eq_top_iff]
    rw [hset]
    exact MeasurableSet.iUnion fun n => (Set.to_countable B).measurableSet.preimage (measurable_pi_apply n)
  rw [← hlaw,Measure.map_apply S.measurable_trajectory hm,hP,hTraj]
  exact (mem_ae_iff_prob_eq_one (hm.preimage (Measurable.of_eval hX))).mp he

end ProSto.Markov
