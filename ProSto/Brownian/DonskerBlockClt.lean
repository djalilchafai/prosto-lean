import ProSto.Brownian.DonskerScalarClt
import ProSto.Brownian.DonskerIidBlockLaw

/-! TLC for the actual disjoint-time blocks on the original space. Their
moving starting points are handled by the proved iid block-law identity,
and their floor lengths by the derived clock ratios. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_block_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P])
    (s t : ℝ≥0) (hst : s < t) :
    TendstoInDistribution
      (fun n ω => donskerBlockSum X n s t ω / Real.sqrt ((n : ℝ)*Var[X 0; P]))
      atTop id (fun _ => P) (gaussianReal 0 (t-s)) := by
  let v := Var[X 0; P]
  let m : ℕ → ℕ := fun n => donskerFloorClock n t - donskerFloorClock n s
  let δ : ℝ := (t : ℝ)-(s : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hst
  have hmTop : Tendsto m atTop atTop := donsker_floor_block_tendsto s t hst
  have hclt := donsker_partial_sum_clt P X hm hi heq hL2 hc hv
  have hr : TendstoInDistribution
      (fun n ω => (∑ k ∈ Finset.range (m n), X k ω) / Real.sqrt ((m n : ℝ)*v))
      atTop id (fun _ => P) (gaussianReal 0 1) :=
    ⟨fun n => hclt.forall_aemeasurable (m n), measurable_id.aemeasurable, hclt.tendsto.comp hmTop⟩
  have hcoef : Tendsto (fun n : ℕ => Real.sqrt ((m n : ℝ)/(n : ℝ))) atTop
      (𝓝 (Real.sqrt δ)) := Real.continuous_sqrt.continuousAt.tendsto.comp
        (donsker_floor_block_ratio s t hst.le)
  have hprob : TendstoInMeasure P (fun n (_ : Ω) => Real.sqrt ((m n : ℝ)/(n : ℝ)))
      atTop (fun _ => Real.sqrt δ) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => hcoef)
  have hs := hr.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2*p.1) (by fun_prop) hprob
    (fun _ => measurable_const.aemeasurable)
  have hmap : (gaussianReal 0 1).map (fun y : ℝ => Real.sqrt δ*y) = gaussianReal 0 (t-s) := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    change (Real.sqrt δ)^2 = ((t-s : ℝ≥0) : ℝ)
    rw [Real.sq_sqrt hδ.le, NNReal.coe_sub hst.le]
  have hs' := ProSto.Markov.sourceDistribution_retarget_law P (gaussianReal 0 1)
    (gaussianReal 0 (t-s)) _ (fun y : ℝ => Real.sqrt δ*y) id hs
    measurable_id.aemeasurable (by simpa only [Measure.map_id] using hmap)
  have hstandard : TendstoInDistribution
      (fun n ω => (∑ k ∈ Finset.range (m n), X k ω) / Real.sqrt ((n : ℝ)*v))
      atTop id (fun _ => P) (gaussianReal 0 (t-s)) := by
    apply ProSto.Markov.sourceDistribution_eventually_ae_eq P (gaussianReal 0 (t-s)) _ _ id hs'
    · intro n
      exact ((Finset.measurable_sum _ (fun k _ => hm k)).div_const _).aemeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℕ), hmTop.eventually_gt_atTop 0] with n hn hmpos
      filter_upwards [] with ω
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hm' : 0 < (m n : ℝ) := Nat.cast_pos.mpr hmpos
      have hv' : 0 < v := hv
      rw [Real.sqrt_div hm'.le, Real.sqrt_mul hm'.le, Real.sqrt_mul hn'.le]
      field_simp [Real.sqrt_ne_zero'.mpr hn', Real.sqrt_ne_zero'.mpr hm', Real.sqrt_ne_zero'.mpr hv']
  constructor
  · intro n
    exact ((donskerBlockSum_measurable X hm n s t).div_const _).aemeasurable
  · exact measurable_id.aemeasurable
  · apply hstandard.tendsto.congr'
    filter_upwards [] with n
    exact Subtype.ext (donsker_block_sum_identDistrib P X hm hi heq n s t
      (Real.sqrt ((n : ℝ)*v))).map_eq.symm

end ProSto.Brownian
