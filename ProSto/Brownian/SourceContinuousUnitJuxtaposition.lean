import ProSto.Brownian.BrownianSourceScalarExistence
import ProSto.Brownian.DonskerPolygonal
import Mathlib.Probability.IdentDistribIndep

/-! Continuous Brownian copies and the exact unit-block concatenation,
French lines 1303–1313. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace ProSto.Brownian

private noncomputable def unitCopy (n : ℕ) (u : unitInterval) (ω : PreBrownianNormalSample) : ℝ :=
  brownianSourceScalarModel ((n : ℝ≥0) + kolconUnitTime u) ω - brownianSourceScalarModel n ω

private theorem unitCopy_ae (n : ℕ) (u : unitInterval) :
    unitCopy n u =ᵐ[preBrownianNormalProduct] brownianActualUnitBlock n u := by
  have h (t : ℝ≥0) := (brownianSourceScalarModel_modification.ae_eq t).trans
    (brownianSourceJuxtaposition_eq_indicator t)
  rw [brownianActualUnitBlock_eq_increment]
  exact ((h _).sub (h _)).trans (brownianActualIncrementBlock_eq_shift n (kolconUnitTime u)).symm

private theorem unitCopy_meas (n : ℕ) (u : unitInterval) : Measurable (unitCopy n u) :=
  (brownianSourceScalarModel_measurable _).sub (brownianSourceScalarModel_measurable n)

private theorem unitCopies_independent :
    iIndepFun (fun n ω u => unitCopy n u ω) preBrownianNormalProduct := by
  have hg := (actualHilbertGaussianVariable_gaussianProcess ActualBrownianHilbert
    (fun p : (n : ℕ) × unitInterval => brownianUnitBlockVector p.1 p.2)).congr
      (fun p => (unitCopy_ae p.1 p.2).symm)
  apply hg.iIndepFun_of_covariance_eq_zero (fun n u => (unitCopy_meas n u).aemeasurable)
  intro n m hnm u v
  have he : covariance (unitCopy n u) (unitCopy m v) preBrownianNormalProduct =
      covariance (brownianActualUnitBlock n u) (brownianActualUnitBlock m v) preBrownianNormalProduct := by
    unfold covariance
    rw [integral_congr_ae (unitCopy_ae n u), integral_congr_ae (unitCopy_ae m v)]
    apply integral_congr_ae
    filter_upwards [unitCopy_ae n u,unitCopy_ae m v] with ω ha hb
    rw [ha,hb]
  exact he.trans ((actualHilbertGaussianVariable_covariance _ _ _).trans
    (brownianUnitBlockVector_orthogonal n m hnm u v))

private theorem unitCopies_law (n : ℕ) :
    preBrownianNormalProduct.map (fun ω u => unitCopy n u ω) =
      preBrownianNormalProduct.map (fun ω u => brownianSourceScalarModel (kolconUnitTime u) ω) := by
  let X := fun t ω => brownianSourceScalarModel ((n : ℝ≥0)+t) ω - brownianSourceScalarModel n ω
  have hm (t : ℝ≥0) : Measurable (X t) := (brownianSourceScalarModel_measurable _).sub
    (brownianSourceScalarModel_measurable _)
  have hl := brownian_preBrownian_path_law_eq _ X brownianSourceScalarModel
    (brownianSourceScalarModel_isBrownian.shift n).toIsPreBrownianReal
    brownianSourceScalarModel_isBrownian.toIsPreBrownianReal hm brownianSourceScalarModel_measurable
  let R := fun (w : ℝ≥0 → ℝ) (u : unitInterval) => w (kolconUnitTime u)
  have hR : Measurable R := Measurable.of_eval (fun u => measurable_pi_apply _)
  have h := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ.map R) hl
  rw [Measure.map_map hR (Measurable.of_eval hm),Measure.map_map hR
    (Measurable.of_eval brownianSourceScalarModel_measurable)] at h
  exact h

/-- A continuous unit-interval Brownian model gives countably many independent
copies. Their displayed finite-sum concatenation is a continuous Brownian motion
on the entire half line. Its defining formula holds for every time and sample. -/
theorem source_continuous_unit_juxtaposition :
    let P := preBrownianNormalProduct
    ∃ (U : ℕ → unitInterval → PreBrownianNormalSample → ℝ)
      (B : ℝ≥0 → PreBrownianNormalSample → ℝ),
      iIndepFun (fun n ω u => U n u ω) P ∧
      (∀ n, IdentDistrib (fun ω u => U n u ω)
        (fun ω u => brownianSourceScalarModel (kolconUnitTime u) ω) P P) ∧
      (∀ n ω, U n 0 ω = 0 ∧ Continuous (fun u => U n u ω)) ∧
      IsBrownianReal B P ∧ (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ t ω, B t ω = (∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, U k 1 ω) +
        U ⌊(t : ℝ)⌋₊ (brownianJuxtapositionRemainder t) ω) ∧
      (∀ u ω, B (kolconUnitTime u) ω = U 0 u ω) := by
  let B := fun t ω => brownianSourceScalarModel t ω - brownianSourceScalarModel 0 ω
  have hc := brownianSourceScalarModel_modification.continuous
  have hj : Continuous kolconUnitTime := continuous_subtypeVal.subtype_mk _
  have hBr : IsBrownianReal B preBrownianNormalProduct := by
    simpa [B] using brownianSourceScalarModel_isBrownian.shift 0
  refine ⟨unitCopy,B,unitCopies_independent,fun n => ⟨(Measurable.of_eval
    (unitCopy_meas n)).aemeasurable,(Measurable.of_eval
    (fun u => brownianSourceScalarModel_measurable (kolconUnitTime u))).aemeasurable,
    unitCopies_law n⟩,?_,hBr,fun ω => (hc ω).sub continuous_const,?_,?_⟩
  · intro n ω
    refine ⟨by simp [unitCopy,show kolconUnitTime 0 = 0 from rfl],?_⟩
    exact ((hc ω).comp (continuous_const.add hj)).sub continuous_const
  · intro t ω
    let j := ⌊(t : ℝ)⌋₊
    have h1 (k : ℕ) : unitCopy k 1 ω =
        brownianSourceScalarModel (k+1 : ℕ) ω - brownianSourceScalarModel k ω := by
      simp [unitCopy,show kolconUnitTime 1 = 1 from rfl]
    have hfrac : (j : ℝ≥0) + kolconUnitTime (brownianJuxtapositionRemainder t) = t := by
      apply NNReal.eq
      change (j : ℝ) + ((t : ℝ) - j) = t
      ring
    change B t ω = (∑ k ∈ Finset.range j, unitCopy k 1 ω) + unitCopy j (brownianJuxtapositionRemainder t) ω
    simp_rw [h1]
    rw [Finset.sum_range_sub (fun k : ℕ => brownianSourceScalarModel k ω) j]
    simp only [unitCopy,hfrac,B,Nat.cast_zero]
    ring
  · intro u ω
    simp [B,unitCopy]

/-- The evaluation map of the printed floor-time concatenation. -/
noncomputable def concatenateUnitPaths (blocks : ℕ → unitInterval → ℝ) (t : ℝ≥0) : ℝ :=
  (∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, blocks k 1) +
    blocks ⌊(t : ℝ)⌋₊ (brownianJuxtapositionRemainder t)

private theorem concatenateUnitPaths_continuous (blocks : ℕ → unitInterval → ℝ)
    (hc : ∀ n, Continuous (blocks n)) (hz : ∀ n, blocks n 0 = 0) :
    Continuous (concatenateUnitPaths blocks) := by
  apply donsker_grid_locallyFinite.continuous
  · ext t
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    exact ⟨⌊(t : ℝ)⌋₊, by exact_mod_cast Nat.floor_le t.2,
      by exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le⟩
  · exact fun _ => isClosed_Icc
  · intro k
    let R := fun t : ℝ≥0 => Set.projIcc 0 1 (by norm_num : (0 : ℝ) ≤ 1) ((t : ℝ)-k)
    apply ContinuousOn.congr (f := fun t : ℝ≥0 => (∑ i ∈ Finset.range k, blocks i 1) + blocks k (R t))
      (continuous_const.add ((hc k).comp (continuous_projIcc.comp
        (NNReal.continuous_coe.sub continuous_const)))).continuousOn
    intro t ht
    have hmem : (t : ℝ)-k ∈ Icc (0 : ℝ) 1 := by
      have h₁ : (k : ℝ) ≤ t := by exact_mod_cast ht.1
      have h₂ : (t : ℝ) ≤ k+1 := by exact_mod_cast ht.2
      exact ⟨by linarith, by linarith⟩
    have hR : (R t : ℝ) = (t : ℝ)-k := congrArg Subtype.val (Set.projIcc_of_mem _ hmem)
    by_cases eq : t = (k : ℝ≥0)+1
    · have hcast : t = ((k+1 : ℕ) : ℝ≥0) := by simpa using eq
      have hj : ⌊(t : ℝ)⌋₊ = k+1 := by rw [hcast, NNReal.coe_natCast, Nat.floor_natCast]
      have hrem : brownianJuxtapositionRemainder t = 0 := by
        apply Subtype.ext
        change (t : ℝ) - ⌊(t : ℝ)⌋₊ = 0
        rw [hj,hcast,NNReal.coe_natCast,sub_self]
      have hR1 : R t = 1 := Subtype.ext (by simpa [eq] using hR)
      simp only [concatenateUnitPaths,hj,hrem,hz,add_zero,Finset.sum_range_succ,hR1]
    · have hj : ⌊(t : ℝ)⌋₊ = k := (Nat.floor_eq_iff t.2).mpr
        ⟨by exact_mod_cast ht.1, by exact_mod_cast lt_of_le_of_ne ht.2 eq⟩
      have hrem : brownianJuxtapositionRemainder t = R t := by
        apply Subtype.ext
        simpa only [brownianJuxtapositionRemainder,brownianJuxtapositionIndex,hj] using hR.symm
      simp [concatenateUnitPaths,hj,hrem]

/-- The construction works on any original probability space carrying independent
copies of a continuous unit Brownian motion. Independence and equality of the
entire unit laws suffice for the concatenated finite-dimensional laws. -/
theorem source_juxtapose_given_unit_copies {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → unitInterval → ℝ)
    (hi : iIndepFun U P)
    (hl : ∀ n, IdentDistrib (U n)
      (fun ω u => brownianSourceScalarModel (kolconUnitTime u) ω) P preBrownianNormalProduct)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (U n ω)) :
    IsBrownianReal (fun t ω => concatenateUnitPaths (fun n => U n ω) t) P ∧
      ∀ᵐ ω ∂P, ∀ u : unitInterval,
        concatenateUnitPaths (fun n => U n ω) (kolconUnitTime u) = U 0 ω u := by
  obtain ⟨V,B,hiV,hlV,_,hB,_,hform,_⟩ := source_continuous_unit_juxtaposition
  have hblocks := IdentDistrib.pi (fun n => (hl n).trans (hlV n).symm) hi hiV
  have hzero (n : ℕ) : ∀ᵐ ω ∂P, U n ω 0 = 0 := by
    have he := ((hl n).comp (measurable_pi_apply (0 : unitInterval))).symm
    exact he.ae_mem_snd (measurableSet_singleton (0 : ℝ))
      brownianSourceScalarModel_isBrownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hfull := ae_all_iff.mpr hzero
  refine ⟨⟨⟨fun I => ?_⟩, ?_⟩, ?_⟩
  · let F := fun (b : ℕ → unitInterval → ℝ) (t : I) => concatenateUnitPaths b t.1
    have hm : Measurable F := by
      apply Measurable.of_eval
      intro t
      change Measurable fun b : ℕ → unitInterval → ℝ =>
        (∑ k ∈ Finset.range ⌊((t.1 : ℝ≥0) : ℝ)⌋₊, b k 1) +
          b ⌊((t.1 : ℝ≥0) : ℝ)⌋₊ (brownianJuxtapositionRemainder t.1)
      exact (Finset.measurable_sum _ fun k _ => (measurable_pi_apply (1 : unitInterval)).comp
          (measurable_pi_apply k : Measurable fun b : ℕ → unitInterval → ℝ => b k)).add
        ((measurable_pi_apply _).comp (measurable_pi_apply _))
    have hid := hblocks.comp hm
    have hh := hB.toIsPreBrownianReal.hasLaw I
    have he : (F ∘ (fun ω n u => V n u ω)) = fun ω => I.restrict (fun t => B t ω) := by
      funext ω t
      exact (hform t ω).symm
    rw [he] at hid
    exact ⟨hid.aemeasurable_fst,hid.map_eq.trans hh.map_eq⟩
  · filter_upwards [ae_all_iff.mpr hc,hfull] with ω hω hz
    exact concatenateUnitPaths_continuous _ hω hz
  · filter_upwards [hfull] with ω hz
    intro u
    by_cases eq : u = 1
    · subst u
      have hrem : brownianJuxtapositionRemainder 1 = 0 := by
        apply Subtype.ext
        simp [brownianJuxtapositionRemainder,brownianJuxtapositionIndex]
      simp [concatenateUnitPaths,show kolconUnitTime 1 = 1 from rfl,hrem,hz]
    · have hu : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => eq (Subtype.ext h))
      have hf : ⌊(kolconUnitTime u : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hu
      have hrem : brownianJuxtapositionRemainder (kolconUnitTime u) = u := by
        apply Subtype.ext
        change (kolconUnitTime u : ℝ) - ⌊(kolconUnitTime u : ℝ)⌋₊ = (u : ℝ)
        rw [hf,Nat.cast_zero,sub_zero]
        rfl
      simp [concatenateUnitPaths,hf,hrem]

/-- The same construction with any positive finite block length L. The unit
parameter u denotes physical time L*u in each input block, so the active block
at t is floor(t/L). -/
theorem source_juxtapose_given_finite_interval_copies {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ≥0) (hL : 0 < L)
    (V : ℕ → Ω → unitInterval → ℝ) (hi : iIndepFun V P)
    (hl : ∀ n, IdentDistrib (V n)
      (fun ω u => brownianSourceScalarModel (L * kolconUnitTime u) ω) P preBrownianNormalProduct)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (V n ω)) :
    IsBrownianReal (fun t ω => concatenateUnitPaths (fun n => V n ω) (t/L)) P := by
  let s := Real.sqrt (L : ℝ)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (show 0 < (L : ℝ) from hL))
  let F := fun (w : unitInterval → ℝ) (u : unitInterval) => s⁻¹ * w u
  let U := fun n ω => F (V n ω)
  have hF : Measurable F := Measurable.of_eval (fun u => measurable_const.mul (measurable_pi_apply u))
  have hiU : iIndepFun U P := hi.comp (fun _ => F) (fun _ => hF)
  let X := fun t ω => s⁻¹ * brownianSourceScalarModel (L*t) ω
  have hX := brownianSourceScalarModel_isBrownian.smul hL.ne'
  have hXm (t : ℝ≥0) : Measurable (X t) := measurable_const.mul (brownianSourceScalarModel_measurable _)
  have hId : IdentDistrib (fun ω t => X t ω) (fun ω t => brownianSourceScalarModel t ω)
      preBrownianNormalProduct preBrownianNormalProduct :=
    ⟨(Measurable.of_eval hXm).aemeasurable,(Measurable.of_eval brownianSourceScalarModel_measurable).aemeasurable,
     brownian_preBrownian_path_law_eq _ X brownianSourceScalarModel hX.toIsPreBrownianReal
       brownianSourceScalarModel_isBrownian.toIsPreBrownianReal hXm brownianSourceScalarModel_measurable⟩
  have hU := source_juxtapose_given_unit_copies P U hiU
    (fun n => ((hl n).comp hF).trans (hId.comp (show Measurable
      (fun (w : ℝ≥0 → ℝ) (u : unitInterval) => w (kolconUnitTime u)) from
      Measurable.of_eval (fun u => measurable_pi_apply _))))
    (fun n => (hc n).mono fun ω hω => continuous_const.mul hω)
  have hscale := hU.1.smul (inv_ne_zero hL.ne')
  convert hscale using 1
  funext t ω
  simp only [NNReal.coe_inv,Real.sqrt_inv,inv_inv,show L⁻¹*t = t/L by rw [div_eq_inv_mul]]
  change concatenateUnitPaths (fun n => V n ω) (t/L) =
    s * concatenateUnitPaths (fun n u => s⁻¹*V n ω u) (t/L)
  simp [concatenateUnitPaths,mul_add,Finset.mul_sum,hs]

end ProSto.Brownian
