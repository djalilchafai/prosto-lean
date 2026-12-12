import ProSto.Markov.SourceLatticeBrownianCLT
import ProSto.Brownian.DonskerBlockClt
import ProSto.Brownian.DonskerBlockVectors
import ProSto.Brownian.DonskerCumulative
import ProSto.Brownian.DonskerArbitraryFiniteDimensional
import Mathlib.Probability.BrownianMotion.Basic

/-! Census exhaustiveness item `cx-markov-a:L0453-L0456` (repair), source
`ch-markov.tex` lines 453–454 (v2), example `ex:mas`: the simple random walk on
`ℤ^d`, `d ≥ 1`, "modélise une diffusion, comme le mouvement brownien, qui en
constitue la limite d'échelle".

Finite-dimensional scaling limit in every dimension `d ≥ 1`: for the walk
`X_{n+1} = X_n + ε_{n+1}` with i.i.d. steps uniform on `{±e_1,…,±e_d}`, the
space-time rescaled process `t ↦ (√d/√n)(X_{⌊nt⌋} − X_0)` converges, jointly at
every finite family of times (repetitions and `t = 0` allowed), to
`(B^1_t,…,B^d_t)` where `B^1,…,B^d` are `d` independent real Brownian motions.
The factor `√d` is the diffusive normalization: one coordinate moves at each
step, so each coordinate has variance `1/d` per step.

Proof: characteristic functions of the joint increment array; independence of
the disjoint time blocks of the vector steps; the scalar block CLT of the
project's Donsker formalization applied to each scalar projection
`⟨a_j, √d ε_m⟩` (variance `‖a_j‖²`); independence of the `d` Brownian
coordinates and of their increments on the target side; then the cumulative-sum
map and sorting of the observation times. -/

open MeasureTheory ProbabilityTheory Filter Set WithLp ProSto.Brownian Complex
open scoped Topology NNReal ENNReal BigOperators

noncomputable section
namespace ProSto.Markov

/-! ### Independence of disjoint blocks of a vector-valued i.i.d. sequence -/

theorem census_disjoint_blocks_independent {Ω E J : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P)
    (s : J → Finset ℕ) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (g : J → E → ℝ) (hg : ∀ j, Measurable (g j)) :
    iIndepFun (fun j ω => ∑ i ∈ s j, g j (X i ω)) P := by
  classical
  let ν := P.map (X 0)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).mpr inferInstance
  let μ := fun j => Measure.infinitePi (fun _ : s j => ν)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j => by dsimp [μ]; infer_instance
  have hl (n : ℕ) : HasLaw (X n) ν P := ⟨(hm n).aemeasurable, (heq n).map_eq⟩
  have hinj : Function.Injective (fun u : (j : J) × s j => u.2.val) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hab
    change a.val = b.val at hab
    have hij : i=j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) a.property (hab ▸ b.property)
    subst j
    congr 1
    exact Subtype.ext hab
  have hseq : HasLaw (fun ω (u : (j : J) × s j) => X u.2.val ω)
      (Measure.infinitePi (fun _ : (j : J) × s j => ν)) P :=
    (hi.precomp hinj).hasLaw_infinitePi (fun u => hl u.2.val)
      (measurable_pi_iff.mpr (fun u : (j : J) × s j => hm u.2.val)).aemeasurable
  have hgroup : HasLaw (fun ω j (i : s j) => X i.val ω) (Measure.infinitePi μ) P := by
    refine ⟨(measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun (i : s j) => hm i.val).aemeasurable, ?_⟩
    change P.map ((MeasurableEquiv.piCurry (fun j (_ : s j) => E)) ∘
      (fun ω (u : (j : J) × s j) => X u.2.val ω)) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _)
      (measurable_pi_iff.mpr (fun u : (j : J) × s j => hm u.2.val)), hseq.map_eq]
    exact Measure.infinitePi_map_piCurry (fun j (_ : s j) => ν)
  have hgi : iIndepFun (fun j ω => (ω j : s j → E)) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hh := donsker_independence_pullback P (Measure.infinitePi μ) _
    (hgroup.measurePreserving (measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun (i : s j) => hm i.val)) _ (fun j => measurable_pi_apply j) hgi
  have hsum := hh.comp (fun j z => ∑ i : s j, g j (z i))
    (fun j => Finset.measurable_sum _ (fun i _ => (hg j).comp (measurable_pi_apply i)))
  convert hsum using 1
  funext j ω
  exact (Finset.sum_coe_sort (s j) (fun i => g j (X i ω))).symm

/-! ### Scalar block CLT, in characteristic-function form, with normalization `√n` -/

theorem census_block_charFun_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (Y n)) (hi : iIndepFun Y P)
    (heq : ∀ n, IdentDistrib (Y n) (Y 0) P P) (hL2 : MemLp (Y 0) 2 P)
    (hc : (∫ ω, Y 0 ω ∂P) = 0) (hv : 0 < Var[Y 0; P])
    (s t : ℝ≥0) (hst : s < t) :
    Tendsto (fun n : ℕ => charFun (P.map (fun ω => donskerBlockSum Y n s t ω /
      Real.sqrt n)) 1) atTop
      (𝓝 (cexp (-((Var[Y 0; P] * ((t - s : ℝ≥0) : ℝ) : ℝ) : ℂ) / 2))) := by
  set v := Var[Y 0; P]
  have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have h := (donsker_block_clt P Y hm hi heq hL2 hc hv s t hst).tendsto_charFun (Real.sqrt v)
  rw [Measure.map_id, charFun_gaussianReal] at h
  convert h using 1
  · funext n
    have hb := donskerBlockSum_measurable Y hm n s t
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (hb.div_const _).aemeasurable (by fun_prop),
      integral_map (hb.div_const _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hr : (1 : ℝ) * (donskerBlockSum Y n s t ω / Real.sqrt n) =
        Real.sqrt v * (donskerBlockSum Y n s t ω / Real.sqrt (n * v)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n)]
      by_cases hn : Real.sqrt (n : ℝ) = 0
      · simp [hn]
      · have hσ' : Real.sqrt v ≠ 0 := hσ.ne'
        field_simp
    change cexp (((1 : ℝ) : ℂ) * ((donskerBlockSum Y n s t ω / Real.sqrt n : ℝ) : ℂ) * I) =
      cexp (((Real.sqrt v : ℝ) : ℂ) * ((donskerBlockSum Y n s t ω / Real.sqrt (n * v) : ℝ) : ℂ) * I)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hr]
  · congr 1
    have hs : (Real.sqrt v : ℂ) ^ 2 = (v : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hv.le]
    push_cast
    rw [hs]
    ring_nf

/-! ### Scalar projections of the lattice steps -/

/-- The scalar projection `⟨a, √d v⟩ = √d Σᵢ aᵢ vᵢ` of a lattice step. -/
def censusLatticeProj {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℤ) : ℝ :=
  Real.sqrt d * ∑ i, a i * (v i : ℝ)

private lemma census_law_memLp {d : ℕ} (hd : 0 < d) (f : (Fin d → ℤ) → ℝ) :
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

private lemma census_law_integral {d : ℕ} (hd : 0 < d) (f : (Fin d → ℤ) → ℝ) :
    ∫ v, f v ∂(latticeStepUniformLaw d hd).toMeasure =
      (2*(d:ℝ))⁻¹ * ∑ s : Fin d × Bool, f (signedCoordinateStep s) := by
  let U := latticeStepUniformLaw d hd
  have hs : U.support = (latticeStepDirections d : Set (Fin d → ℤ)) := by
    simp [U,latticeStepUniformLaw]
  have hres := U.restrict_toMeasure_support
  rw [hs] at hres
  change ∫ v, f v ∂U.toMeasure = _
  rw [← hres,setIntegral_finset _ ((census_law_memLp hd f).integrable (by norm_num)).integrableOn]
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

private lemma census_proj_signed {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) (b : Bool) :
    censusLatticeProj a (signedCoordinateStep (i,b)) =
      Real.sqrt d * ((if b then 1 else -1) * a i) := by
  unfold censusLatticeProj
  congr 1
  rw [Finset.sum_eq_single i]
  · cases b <;> simp [signedCoordinateStep]
  · intro j _ hj
    simp [signedCoordinateStep, hj]
  · simp

/-- Mean zero and variance `‖a‖²` of the projected uniform lattice step. -/
theorem census_lattice_proj_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (U : Ω → Fin d → ℤ)
    (hU : HasLaw U (latticeStepUniformLaw d hd).toMeasure P) (a : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => censusLatticeProj a (U ω)) 2 P ∧
    (∫ ω, censusLatticeProj a (U ω) ∂P) = 0 ∧
    Var[fun ω => censusLatticeProj a (U ω); P] = ‖a‖ ^ 2 := by
  have hp : Measurable (censusLatticeProj a) := Measurable.of_discrete
  have hmean : (∫ ω, censusLatticeProj a (U ω) ∂P) = 0 := by
    rw [show (∫ ω, censusLatticeProj a (U ω) ∂P) = _ from
      hU.integral_comp hp.aestronglyMeasurable, census_law_integral, Fintype.sum_prod_type]
    simp [census_proj_signed]
  refine ⟨hU.memLp_comp (census_law_memLp hd (censusLatticeProj a)), hmean, ?_⟩
  have hmX : AEMeasurable (fun ω => censusLatticeProj a (U ω)) P :=
    hp.comp_aemeasurable hU.aemeasurable
  rw [variance_eq_integral hmX, hmean]
  simp only [sub_zero]
  rw [show (∫ ω, (censusLatticeProj a (U ω))^2 ∂P) = _ from
    hU.integral_comp (hp.pow_const 2).aestronglyMeasurable, census_law_integral,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, census_proj_signed, Bool.false_eq_true, ite_false, ite_true,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), neg_sq]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
  ring

/-! ### Joint convergence of the increment array -/

/-- Increment form of the finite-dimensional scaling limit: for ordered times
`u₀ < u₁ < … < u_k`, the array of rescaled block increments
`(√d/√n) Σ_{⌊n u_j⌋ ≤ m < ⌊n u_{j+1}⌋} ε_m^{(i)}` converges in law to the array of
Brownian increments `B^i_{u_{j+1}} − B^i_{u_j}` of `d` independent real Brownian
motions. -/
theorem census_lattice_walk_increment_fdd {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (U : ℕ → Ω → Fin d → ℤ) (hUm : ∀ n, Measurable (U n)) (hi : iIndepFun U P)
    (hU : ∀ n, HasLaw (U n) (latticeStepUniformLaw d hd).toMeasure P)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : Fin d → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) Q) (hBI : iIndepFun (fun i ω => fun t => B i t ω) Q)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : StrictMono u) :
    TendstoInDistribution (fun (n : ℕ) ω => toLp 2 (fun p : Fin k × Fin d =>
      Real.sqrt d / Real.sqrt n * ∑ m ∈ Finset.Ico (donskerFloorClock n (u p.1.castSucc))
        (donskerFloorClock n (u p.1.succ)), (U m ω p.2 : ℝ)))
      atTop (fun ω => toLp 2 (fun p : Fin k × Fin d =>
        B p.2 (u p.1.succ) ω - B p.2 (u p.1.castSucc) ω)) (fun _ => P) Q := by
  classical
  have hBm : ∀ i t, AEMeasurable (B i t) Q := fun i t =>
    ((hB i).toIsPreBrownianReal.hasLaw_eval t).aemeasurable
  have heqU : ∀ n, IdentDistrib (U n) (U 0) P P := fun n => (hU n).identDistrib (hU 0)
  let I : ℕ → Fin k → Finset ℕ := fun n j =>
    Finset.Ico (donskerFloorClock n (u j.castSucc)) (donskerFloorClock n (u j.succ))
  let row : EuclideanSpace ℝ (Fin k × Fin d) → Fin k → EuclideanSpace ℝ (Fin d) :=
    fun a j => toLp 2 (fun i => a (j, i))
  let Δ : Fin k → ℝ≥0 := fun j => u j.succ - u j.castSucc
  have hsrc (n : ℕ) (a : EuclideanSpace ℝ (Fin k × Fin d)) (ω : Ω) :
      inner ℝ (toLp 2 (fun p : Fin k × Fin d =>
      Real.sqrt d / Real.sqrt n * ∑ m ∈ Finset.Ico (donskerFloorClock n (u p.1.castSucc))
        (donskerFloorClock n (u p.1.succ)), (U m ω p.2 : ℝ))) a =
      ∑ j, (∑ m ∈ I n j, censusLatticeProj (row a j) (U m ω)) / Real.sqrt n := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
      censusLatticeProj, row, I]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have htgt (a : EuclideanSpace ℝ (Fin k × Fin d)) (ω : Ω') :
      inner ℝ (toLp 2 (fun p : Fin k × Fin d =>
        B p.2 (u p.1.succ) ω - B p.2 (u p.1.castSucc) ω)) a =
      ∑ i, ∑ j, a (j, i) * (B i (u j.succ) ω - B i (u j.castSucc) ω) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hXm : ∀ n : ℕ, AEMeasurable (fun ω => toLp 2 (fun p : Fin k × Fin d =>
      Real.sqrt d / Real.sqrt n * ∑ m ∈ Finset.Ico (donskerFloorClock n (u p.1.castSucc))
        (donskerFloorClock n (u p.1.succ)), (U m ω p.2 : ℝ))) P := by
    intro n
    exact (by fun_prop : Measurable (toLp 2 : (Fin k × Fin d → ℝ) → _)).comp_aemeasurable
      (Measurable.aemeasurable (measurable_pi_iff.mpr fun p => (Finset.measurable_sum _
        fun m _ => (Measurable.of_discrete (f := fun v : Fin d → ℤ => (v p.2 : ℝ))).comp (hUm m)).const_mul _))
  have hYm : AEMeasurable (fun ω => toLp 2 (fun p : Fin k × Fin d =>
        B p.2 (u p.1.succ) ω - B p.2 (u p.1.castSucc) ω)) Q :=
    (by fun_prop : Measurable (toLp 2 : (Fin k × Fin d → ℝ) → _)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun p => (hBm _ _).sub (hBm _ _))
  refine TendstoInDistribution.of_tendsto_charFun hXm hYm fun a => ?_
  rw [charFun_map_eq_charFun_map_inner_one hYm a]
  refine Tendsto.congr (fun n => (charFun_map_eq_charFun_map_inner_one (hXm n) a).symm) ?_
  simp_rw [hsrc, htgt]
  -- source side
  let Z : ℕ → Fin k → Ω → ℝ := fun n j ω =>
    (∑ m ∈ I n j, censusLatticeProj (row a j) (U m ω)) / Real.sqrt n
  have hZm (n : ℕ) (j : Fin k) : Measurable (Z n j) :=
    (Finset.measurable_fun_sum _ fun m _ =>
      (Measurable.of_discrete (f := censusLatticeProj (row a j))).comp (hUm m)).div_const _
  have hZi (n : ℕ) : iIndepFun (Z n) P :=
    (census_disjoint_blocks_independent P U hUm hi heqU (I n)
      (donsker_ordered_block_sets_disjoint u hu.monotone n)
      (fun j => censusLatticeProj (row a j)) (fun _ => Measurable.of_discrete)).comp
      (fun _ y => y / Real.sqrt n) (fun _ => measurable_id.div_const _)
  have hfac (n : ℕ) : charFun (P.map (fun ω => ∑ j, Z n j ω)) 1 =
      ∏ j, charFun (P.map (Z n j)) 1 := by
    rw [(hZi n).charFun_map_fun_sum_eq_prod (fun j => (hZm n j).aemeasurable),
      Finset.prod_apply]
  have hblock (j : Fin k) : Tendsto (fun n => charFun (P.map (Z n j)) 1) atTop
      (𝓝 (cexp (-((‖row a j‖ ^ 2 * (Δ j : ℝ) : ℝ) : ℂ) / 2))) := by
    by_cases hz : row a j = 0
    · have hZ0 (n : ℕ) : Z n j = fun _ => 0 := by
        funext ω
        simp [Z, hz, censusLatticeProj]
      simp only [hZ0, hz, Measure.map_const, measure_univ, one_smul, charFun_dirac]
      simp
    · let Y : ℕ → Ω → ℝ := fun m ω => censusLatticeProj (row a j) (U m ω)
      obtain ⟨hL2, hmean, hvar⟩ := census_lattice_proj_moments P hd (U 0) (hU 0) (row a j)
      have hv : 0 < Var[Y 0; P] := by
        change 0 < Var[fun ω => censusLatticeProj (row a j) (U 0 ω); P]
        rw [hvar]
        exact pow_pos (norm_pos_iff.mpr hz) 2
      have h := census_block_charFun_tendsto P Y
        (fun m => (Measurable.of_discrete (f := censusLatticeProj (row a j))).comp (hUm m))
        (hi.comp (fun _ => censusLatticeProj (row a j)) (fun _ => Measurable.of_discrete))
        (fun m => (heqU m).comp (Measurable.of_discrete (f := censusLatticeProj (row a j))))
        hL2 hmean hv
        (u j.castSucc) (u j.succ) (hu (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
      change Var[fun ω => censusLatticeProj (row a j) (U 0 ω); P] = _ at hvar
      rw [show Var[Y 0; P] = ‖row a j‖ ^ 2 from hvar] at h
      convert h using 4 with n
      funext ω
      simp only [Z, Y, I, donskerBlockSum_eq_Ico]
  -- target side
  let H : Fin d → Ω' → ℝ := fun i ω =>
    ∑ j, a (j, i) * (B i (u j.succ) ω - B i (u j.castSucc) ω)
  have hHi : iIndepFun H Q :=
    hBI.comp (fun i (w : ℝ≥0 → ℝ) => ∑ j, a (j, i) * (w (u j.succ) - w (u j.castSucc)))
      (fun i => Finset.measurable_fun_sum _ fun j _ =>
        (by fun_prop : Measurable fun w : ℝ≥0 → ℝ => a (j, i) * (w (u j.succ) - w (u j.castSucc))))
  have hHm (i : Fin d) : AEMeasurable (H i) Q :=
    Finset.aemeasurable_fun_sum _ fun j _ => ((hBm _ _).sub (hBm _ _)).const_mul _
  have hnd (j : Fin k) : ((nnDist (u j.succ).1 (u j.castSucc).1 : ℝ≥0) : ℝ) = (Δ j : ℝ) := by
    simp only [NNReal.val_eq_coe]
    have hst : u j.castSucc ≤ u j.succ := hu.monotone (show j.castSucc ≤ j.succ from Fin.castSucc_lt_succ.le)
    have hR : (u j.castSucc : ℝ) ≤ (u j.succ : ℝ) := hst
    rw [coe_nnDist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hR)]
    simp only [Δ, NNReal.coe_sub hst]
  have hH (i : Fin d) : charFun (Q.map (H i)) 1 =
      ∏ j, cexp (-((a (j, i) ^ 2 * (Δ j : ℝ) : ℝ) : ℂ) / 2) := by
    have hinc := ((hB i).toIsPreBrownianReal.hasIndepIncrements k u hu.monotone).comp
      (fun j y => a (j, i) * y) (fun j => measurable_id.const_mul _)
    have e := hinc.charFun_map_fun_sum_eq_prod
      (fun j => ((hBm _ _).sub (hBm _ _)).const_mul _)
    refine (congrFun e 1).trans ?_
    rw [Finset.prod_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hl := gaussianReal_const_mul
      ((hB i).toIsPreBrownianReal.hasLaw_sub (u j.succ) (u j.castSucc)) (a (j, i))
    rw [hl.map_eq, charFun_gaussianReal]
    congr 1
    rw [NNReal.coe_mul, hnd j]
    push_cast
    ring
  change Tendsto (fun n => charFun (P.map (fun ω => ∑ j, Z n j ω)) 1) atTop
    (𝓝 (charFun (Q.map (fun ω => ∑ i, H i ω)) 1))
  rw [hHi.charFun_map_fun_sum_eq_prod hHm, Finset.prod_apply]
  simp_rw [hH]
  refine Tendsto.congr (fun n => (hfac n).symm) ?_
  convert tendsto_finsetProd _ (fun j _ => hblock j) using 2
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [row]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div]

/-! ### Positions at ordered times, then at arbitrary finite families of times -/

/-- Rescaled positions at ordered times `0 = u₀ < u₁ < … < u_k`. -/
theorem census_lattice_walk_position_fdd_ordered {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (U : ℕ → Ω → Fin d → ℤ) (hUm : ∀ n, Measurable (U n)) (hi : iIndepFun U P)
    (hU : ∀ n, HasLaw (U n) (latticeStepUniformLaw d hd).toMeasure P)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : Fin d → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) Q) (hBI : iIndepFun (fun i ω => fun t => B i t ω) Q)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : StrictMono u) (hu0 : u 0 = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => toLp 2 (fun p : Fin k × Fin d =>
      Real.sqrt d / Real.sqrt n *
        ∑ m ∈ Finset.range (donskerFloorClock n (u p.1.succ)), (U m ω p.2 : ℝ)))
      atTop (fun ω => toLp 2 (fun p : Fin k × Fin d => B p.2 (u p.1.succ) ω))
      (fun _ => P) Q := by
  let G : EuclideanSpace ℝ (Fin k × Fin d) → EuclideanSpace ℝ (Fin k × Fin d) :=
    fun z => toLp 2 (fun p => donskerCumulative k (fun l => z (l, p.2)) p.1)
  have hG : Continuous G := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro p
    exact (continuous_apply p.1).comp ((donskerCumulative_continuous k).comp
      (continuous_pi fun l => (continuous_apply (l, p.2)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin k × Fin d => ℝ))))
  have hs := (census_lattice_walk_increment_fdd P hd U hUm hi hU Q B hB hBI u hu).continuous_comp hG
  apply TendstoInDistribution.congr (h := hs)
  · intro n
    filter_upwards [] with ω
    change toLp 2 _ = toLp 2 _
    congr 1
    funext p
    let f : Fin (k+1) → ℝ := fun l => Real.sqrt d / Real.sqrt n *
      ∑ m ∈ Finset.range (donskerFloorClock n (u l)), (U m ω p.2 : ℝ)
    have he : (fun l : Fin k => Real.sqrt d / Real.sqrt n *
        ∑ m ∈ Finset.Ico (donskerFloorClock n (u l.castSucc)) (donskerFloorClock n (u l.succ)),
          (U m ω p.2 : ℝ)) = fun l => f l.succ - f l.castSucc := by
      funext l
      simp only [f]
      rw [Finset.sum_Ico_eq_sub _ (donskerFloorClock_mono n
        (hu.monotone (show l.castSucc ≤ l.succ from Fin.castSucc_lt_succ.le)))]
      ring
    change donskerCumulative k (fun l => Real.sqrt d / Real.sqrt n *
        ∑ m ∈ Finset.Ico (donskerFloorClock n (u l.castSucc)) (donskerFloorClock n (u l.succ)),
          (U m ω p.2 : ℝ)) p.1 = _
    rw [he, donskerCumulative_adjacent]
    have hf0 : f 0 = 0 := by simp [f, hu0, donskerFloorClock]
    change f p.1.succ - f 0 = f p.1.succ
    rw [hf0, sub_zero]
  · filter_upwards [ae_all_iff.mpr fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero]
      with ω hz
    change toLp 2 _ = toLp 2 _
    congr 1
    funext p
    change donskerCumulative k (fun l => B p.2 (u l.succ) ω - B p.2 (u l.castSucc) ω) p.1 = _
    rw [donskerCumulative_adjacent k (fun l => B p.2 (u l) ω)]
    simp only [hu0, hz p.2, sub_zero]

/-- **Finite-dimensional scaling limit of the simple random walk on `ℤ^d`**
(`ch-markov.tex` lines 453–454, every `d ≥ 1`). Let `X_{n+1} = X_n + ε_{n+1}` with
`(ε_m)` i.i.d. uniform on `{±e_1,…,±e_d}` (any `X_0`). For every finite family of
times `t : ι → ℝ≥0` (repetitions and zero allowed), the rescaled positions
`(√d/√n)(X_{⌊n t_l⌋} − X_0)` converge in law, jointly in `(l, i)`, to
`(B^i_{t_l})` where `B^1,…,B^d` are independent real Brownian motions. -/
theorem census_lattice_walk_brownian_fdd {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (hd : 0 < d) (X U : ℕ → Ω → Fin d → ℤ) (hUm : ∀ n, Measurable (U n))
    (hi : iIndepFun U P) (hU : ∀ n, HasLaw (U n) (latticeStepUniformLaw d hd).toMeasure P)
    (hstep : ∀ n ω, X (n+1) ω = X n ω + U n ω)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : Fin d → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) Q) (hBI : iIndepFun (fun i ω => fun t => B i t ω) Q)
    (t : ι → ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) ω => toLp 2 (fun q : ι × Fin d =>
      Real.sqrt d / Real.sqrt n *
        ((X (donskerFloorClock n (t q.1)) ω q.2 - X 0 ω q.2 : ℤ) : ℝ)))
      atTop (fun ω => toLp 2 (fun q : ι × Fin d => B q.2 (t q.1) ω)) (fun _ => P) Q := by
  classical
  let S : Finset ℝ≥0 := insert 0 (Finset.univ.image t)
  have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  let e : Fin (k+1) ≃o S := S.orderIsoOfFin hk
  let u : Fin (k+1) → ℝ≥0 := fun i => (e i).val
  have hu : StrictMono u := fun i j hij => e.strictMono hij
  have hu0 : u 0 = 0 := by
    have hh := hu.monotone (Fin.zero_le (e.symm ⟨0, Finset.mem_insert_self _ _⟩))
    simpa only [u, e.apply_symm_apply, zero_le, nonpos_iff_eq_zero] using hh
  have ht (l : ι) : t l ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)
  let r : ι → Fin (k+1) := fun l => e.symm ⟨t l, ht l⟩
  have hr (l : ι) : u (r l) = t l := by simp only [u, r, e.apply_symm_apply]
  let G : EuclideanSpace ℝ (Fin k × Fin d) → EuclideanSpace ℝ (ι × Fin d) :=
    fun z => toLp 2 (fun q => donskerPrependZero (fun l => z (l, q.2)) (r q.1))
  have hG : Continuous G := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro q
    exact (continuous_apply (r q.1)).comp ((donskerPrependZero_continuous k).comp
      (continuous_pi fun l => (continuous_apply (l, q.2)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin k × Fin d => ℝ))))
  have hs := (census_lattice_walk_position_fdd_ordered P hd U hUm hi hU Q B hB hBI u hu
    hu0).continuous_comp hG
  have hpos (n : ℕ) (ω : Ω) (i : Fin d) (N : ℕ) :
      ((X N ω i - X 0 ω i : ℤ) : ℝ) = ∑ m ∈ Finset.range N, (U m ω i : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, hstep, Pi.add_apply]
      push_cast
      ring
  apply TendstoInDistribution.congr (h := hs)
  · intro n
    filter_upwards [] with ω
    change toLp 2 _ = toLp 2 _
    congr 1
    funext q
    have hsch := donskerPrependZero_schedule (fun s => Real.sqrt d / Real.sqrt n *
      ∑ m ∈ Finset.range (donskerFloorClock n s), (U m ω q.2 : ℝ))
      (by simp [donskerFloorClock]) u hu0
    change donskerPrependZero (fun l : Fin k => Real.sqrt d / Real.sqrt n *
      ∑ m ∈ Finset.range (donskerFloorClock n (u l.succ)), (U m ω q.2 : ℝ)) (r q.1) = _
    rw [hsch]
    simp only [hr, hpos n ω q.2]
  · filter_upwards [ae_all_iff.mpr fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero]
      with ω hz
    change toLp 2 _ = toLp 2 _
    congr 1
    funext q
    change donskerPrependZero (fun l : Fin k => B q.2 (u l.succ) ω) (r q.1) = _
    rw [donskerPrependZero_schedule (fun s => B q.2 s ω) (hz q.2) u hu0]
    simp only [hr]

end ProSto.Markov
