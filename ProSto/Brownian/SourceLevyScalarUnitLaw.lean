import ProSto.Brownian.SourceLevyScalarUnitInputs
import ProSto.Brownian.SourceLevyArrayLindeberg
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The unit-time marginal of a continuous zero-start martingale with
compensated square M²−t is standard normal, proved by the martingale CLT
for the actual increments of uniform partitions. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Martingales
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

theorem levy_scalar_unit_law (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h0 : M 0 =ᵐ[P] 0)
    (hSq : Martingale (fun t ω => (M t ω)^2-(t:ℝ)) F P) :
    HasLaw (M 1) (gaussianReal 0 1) P := by
  let D := fun n : ℕ => bmvarUniformPartition 0 1 zero_lt_one (n-1)
  have hDn (n : ℕ) (hn : 0 < n) : (D n).numSteps = n := by change n-1+1=n;omega
  have hmesh : Tendsto (fun n => intervalPartitionMesh (D n)) atTop (𝓝 0) :=
    (bmvarUniformPartition_mesh_tendsto 0 1 zero_lt_one).comp (tendsto_sub_atTop_nat 1)
  let q := fun n k => ((D n).point k).toNNReal
  have hq (n) : Monotone (q n) := fun _ _ h => Real.toNNReal_le_toNNReal ((D n).point_monotone h)
  have hq0 (n) : q n 0 = 0 := by simp [q,(D n).point_zero]
  have hq1 (n) (hn : 0 < n) : q n n = 1 := by
    change ((D n).point n).toNNReal = 1
    rw [show (D n).point n = 1 by simpa only [hDn n hn] using (D n).point_last]; norm_num
  let G : ℕ → Filtration ℕ mΩ := fun n => ⟨fun k => F (q n k),fun _ _ h => F.mono (hq n h),fun k => F.le _⟩
  let X := fun n k ω => M (q n (k+1)) ω-M (q n k) ω
  have hXm (n k) : StronglyMeasurable[G n (k+1)] (X n k) :=
    (hM.1 _).sub ((hM.1 _).mono (F.mono (hq n (Nat.le_succ k))))
  have hX2 (n k) : MemLp (X n k) 2 P := (h2 _).sub (h2 _)
  have hmean (n k) : P[X n k | G n k] =ᵐ[P] 0 :=
    (levy_scalar_increment_inputs hM h2 hSq (hq n (Nat.le_succ k))).1
  have hvar (n k) : martingaleCltConditionalVariance P (G n) (X n) k =ᵐ[P]
      fun _ => (q n (k+1):ℝ) - q n k := (levy_scalar_increment_inputs hM h2 hSq (hq n (Nat.le_succ k))).2
  have hvs (n) : martingaleCltArrayVariance P G X n =ᵐ[P] fun _ => (q n n : ℝ) := by
    filter_upwards [ae_all_iff.mpr (hvar n)] with ω hh
    change (∑ k ∈ Finset.range n, martingaleCltConditionalVariance P (G n) (X n) k ω) = (q n n : ℝ)
    simp only [hh,Finset.sum_range_sub (fun k => (q n k:ℝ)),hq0,NNReal.coe_zero,sub_zero]
  have hQ : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range n, (X n k ω)^2) atTop (fun _ => 1) := by
    have hh := ((levy_scalar_unit_quadratic_variation hM hc h0 hSq).mesh_limit 1).comp (tendsto_comap_iff.mpr hmesh)
    apply TendstoInMeasure.congr' _ (EventuallyEq.rfl) hh
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply ae_of_all
    intro ω
    change (∑ k ∈ Finset.range (D n).numSteps, |X n k ω|^2) = _
    simp only [hDn n hn,sq_abs]
  have hQmean : ∀ᶠ n in atTop, (∫ ω, ∑ k ∈ Finset.range n, (X n k ω)^2 ∂P) = 1 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [integral_finsetSum _ (fun k _ => (hX2 n k).integrable_sq)]
    have hi (k) : (∫ ω,(X n k ω)^2 ∂P)=(q n (k+1):ℝ)-q n k := by
      rw [← integral_condExp ((G n).le k)]
      change (∫ ω,martingaleCltConditionalVariance P (G n) (X n) k ω ∂P) = _
      rw [integral_congr_ae (hvar n k)]
      simp
    simp only [hi,Finset.sum_range_sub (fun k => (q n k:ℝ)),hq1 n hn,hq0,NNReal.coe_zero,NNReal.coe_one,sub_zero]
  have hsmall (ε : ℝ) (he : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k < n, |X n k ω| ≤ ε := by
    filter_upwards [hc] with ω hω
    let f := fun t : ℝ => M t.toNNReal ω
    have hf : ContinuousOn f (Icc 0 1) := (hω.comp (by fun_prop : Continuous Real.toNNReal)).continuousOn
    obtain ⟨η,hη,hc'⟩ := (Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)) ε he
    filter_upwards [hmesh.eventually (gt_mem_nhds hη),eventually_gt_atTop (0:ℕ)] with n hn hn' k hk
    have hk' : k < (D n).numSteps := by rwa [hDn n hn']
    have hd : dist ((D n).point (k+1)) ((D n).point k) < η := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ((D n).strict_mono k hk'))]
      exact ((D n).step_le_mesh k hk').trans_lt hn
    exact (hc' _ ((D n).point_in_interval _ hk') _ ((D n).point_in_interval _ hk'.le) hd).le
  have hcst : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (1:ℝ)) atTop (fun _ => 1) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => tendsto_const_nhds)
  have hvl : TendstoInMeasure P (martingaleCltArrayVariance P G X) atTop (fun _ => 1) := by
    apply hcst.congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simpa only [hq1 n hn,NNReal.coe_one] using (hvs n).symm
  have hclt := martingaleClt_characteristic_integral_limit P G X hXm hX2 hmean 1 zero_le_one
    (fun n => (hvs n).mono fun ω he => by rw [he]; cases n with | zero => simp [hq0] | succ n => rw [hq1 _ (Nat.zero_lt_succ n)]; rfl)
    hvl (fun ε he => levy_array_lindeberg P G X (fun n k => ((hXm n k).mono ((G n).le _)).measurable)
      hX2 hQ hQmean ε (hsmall ε he))
  have hprefix (n : ℕ) (hn : 0 < n) : (fun ω => martingaleCltPrefix (fun k => X n k ω) n) =ᵐ[P] M 1 := by
    filter_upwards [h0] with ω hh
    change M 0 ω = 0 at hh
    simp only [martingaleCltPrefix,X,Finset.sum_range_sub (fun k => M (q n k) ω),hq1 n hn,hq0,hh,sub_zero]
  have hme := ((hM.1 1).mono (F.le _)).measurable
  refine ⟨hme.aemeasurable, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_apply_real,integral_map hme.aemeasurable (by fun_prop),charFun_gaussianReal]
  have he := tendsto_nhds_unique (hclt t) (b := ∫ ω, Complex.exp (((t*M 1 ω:ℝ):ℂ)*Complex.I) ∂P)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact integral_congr_ae ((hprefix n hn).mono fun ω h => by simp only [h])))
  convert he.symm using 1
  · apply integral_congr_ae
    filter_upwards with ω
    push_cast
    ring_nf
  · congr 1;push_cast;ring

end ProSto.Brownian
