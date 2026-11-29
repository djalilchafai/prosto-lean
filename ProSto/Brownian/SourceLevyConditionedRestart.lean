import ProSto.Brownian.SourceLevyScalarUnitLaw
import ProSto.Brownian.GaussianScaledLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Restart and normalize a scalar martingale at a deterministic time on
the original space conditioned by any positive-probability past event. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem levy_martingale_condition_initial {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) {A : Set Ω} (ha : MeasurableSet[F 0] A) (hp : P A ≠ 0) :
    Martingale M F (cond P A) := by
  let Q := cond P A
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hp
  have hi (r) : Integrable (M r) Q :=
    (hM.integrable r).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hp)
  refine ⟨hM.1,fun i j hij => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le i) (hi j) (fun _ _ _ => (hi i).integrableOn)
    _ (hM.1 i).aestronglyMeasurable
  intro S hS _
  change (∫ ω in S,M i ω ∂(cond P A)) = ∫ ω in S,M j ω ∂(cond P A)
  simp only [ProbabilityTheory.cond,Measure.restrict_smul,integral_smul_measure,Measure.restrict_restrict (F.le i S hS)]
  rw [hM.setIntegral_eq hij (hS.inter (F.mono bot_le _ ha))]

theorem levy_scalar_conditioned_increment {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (c : ℝ) (hc0 : 0 < c)
    (hSq : Martingale (fun t ω => (M t ω)^2-(t:ℝ)*c) F P)
    (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[F s] A) (hp : P A ≠ 0) :
    HasLaw (fun ω => M t ω-M s ω) (gaussianReal 0 (c*((t:ℝ)-s)).toNNReal) (cond P A) := by
  let H := t-s
  let q := fun r : ℝ≥0 => s+H*r
  have hq : Monotone q := fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (show 0 ≤ H from bot_le)) _
  let G : Filtration ℝ≥0 mΩ := ⟨fun r => F (q r),fun _ _ h => F.mono (hq h),fun r => F.le _⟩
  let σ := Real.sqrt (c*((t:ℝ)-s))
  have hpos : 0 < c*((t:ℝ)-s) := mul_pos hc0 (sub_pos.mpr (by exact_mod_cast hst))
  have hspos : 0 < σ := Real.sqrt_pos.mpr hpos
  have hs2 : σ^2 = c*((t:ℝ)-s) := Real.sq_sqrt hpos.le
  have hq0 : q 0=s := by simp [q]
  have hq1 : q 1=t := by simp [q,H,add_tsub_cancel_of_le hst.le]
  have hqr (r) : (q r:ℝ)=(s:ℝ)+((t:ℝ)-s)*(r:ℝ) := by simp [q,H,NNReal.coe_sub hst.le]
  have hY : Martingale (fun r => M (q r)) G P := ⟨fun _ => hM.1 _,fun _ _ h => hM.2 _ _ (hq h)⟩
  have hYsq : Martingale (fun r ω => (M (q r) ω)^2-(q r:ℝ)*c) G P :=
    ⟨fun _ => hSq.1 _,fun _ _ h => hSq.2 _ _ (hq h)⟩
  have hsm : StronglyMeasurable[G 0] (M s) := hq0 ▸ hM.1 (q 0)
  have hMs : Martingale (fun (_ : ℝ≥0) => M s) G P := martingale_const_fun G P hsm (hM.integrable s)
  have hCross : Martingale (fun r ω => M s ω*M (q r) ω) G P := by
    refine ⟨fun r => (hMs.1 r).mul (hY.1 r),?_⟩
    intro r r' h
    exact (condExp_mul_of_stronglyMeasurable_left (hMs.1 r) ((h2 s).integrable_mul (h2 (q r')))
      (hY.integrable r')).trans ((hY.2 _ _ h).mono fun ω he => congrArg (fun x => M s ω*x) he)
  have hK : Martingale (fun (_ : ℝ≥0) ω => (M s ω)^2+(s:ℝ)*c) G P :=
    martingale_const_fun G P ((hsm.pow 2).add stronglyMeasurable_const) ((h2 s).integrable_sq.add (integrable_const _))
  let N := fun r ω => (M (q r) ω-M s ω)/σ
  have hN : Martingale N G P := by
    convert (hY.sub hMs).smul σ⁻¹ using 1
    funext r ω; dsimp [N];ring
  have hN2 (r) : MemLp (N r) 2 P := by simpa only [N,div_eq_inv_mul,Pi.sub_apply] using ((h2 _).sub (h2 s)).const_mul σ⁻¹
  have hNsq : Martingale (fun r ω => (N r ω)^2-(r:ℝ)) G P := by
    convert ((hYsq.sub (hCross.smul 2)).add hK).smul (σ^2)⁻¹ using 1
    funext r ω
    dsimp [N]
    rw [hqr]
    field_simp [hspos.ne']
    nlinarith [congrArg (fun z : ℝ => z*(r:ℝ)) hs2]
  have ha0 : MeasurableSet[G 0] A := by change MeasurableSet[F (q 0)] A; rwa [hq0]
  let Q := cond P A
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hp
  have hcQ : ∀ᵐ ω ∂Q, Continuous (fun r => N r ω) := cond_absolutelyContinuous.ae_le
    (hc.mono fun ω h => ((h.comp (show Continuous q by dsimp [q];fun_prop)).sub continuous_const).div_const _)
  have hN0 : N 0 =ᵐ[Q] 0 := ae_of_all _ (fun ω => by simp [N,hq0])
  have hstd := levy_scalar_unit_law (levy_martingale_condition_initial hN ha0 hp)
    (fun r => ((hN2 r).restrict A).smul_measure (ENNReal.inv_ne_top.mpr hp))
    hcQ hN0 (levy_martingale_condition_initial hNsq ha0 hp)
  have hsc := sqrt_mul_standard_gaussian_hasLaw Q (N 1) hstd _ hpos.le
  have he : (fun ω => Real.sqrt (c*((t:ℝ)-s))*N 1 ω) = (fun ω => M t ω-M s ω) := by
    funext ω; change σ*((M (q 1) ω-M s ω)/σ) = _;rw [hq1];field_simp
  exact he ▸ hsc

end ProSto.Brownian
