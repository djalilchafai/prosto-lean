import ProSto.Martingales.MartingaleCltSourceNormalization
import ProSto.Martingales.MartingaleCltLocalizationReduction

/-! The first reduction in the active `tlcmart` proof: M_0/sigma_n tends
to zero in L², so removing the initial value does not alter the target law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleClt_initial_value_L2_tendsto (f : Ω → ℝ) (hf : MemLp f 2 P)
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun n => eLpNorm (fun ω => f ω/σ n) 2 P) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp hσ
  have hn : Tendsto (fun n => ‖(σ n)⁻¹‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,ENNReal.ofReal_zero,ofReal_norm] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hi.norm
  have hm := ENNReal.Tendsto.mul_const hn (Or.inr hf.eLpNorm_ne_top)
  simp only [zero_mul] at hm
  apply hm.congr'
  exact .of_forall fun n => by
    change ‖(σ n)⁻¹‖ₑ * eLpNorm f 2 P = eLpNorm (fun ω => f ω/σ n) 2 P
    have he : (fun ω => f ω/σ n) = (σ n)⁻¹ • f := by
      funext ω
      simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [he,eLpNorm_const_smul]

theorem martingaleClt_initial_value_distribution_reduction
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop)
    (hcenter : TendstoInDistribution (fun n ω => (M n ω-M 0 ω)/σ n) atTop id
      (fun _ => P) (gaussianReal 0 1)) :
    TendstoInDistribution (fun n ω => M n ω/σ n) atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hp : TendstoInMeasure P (fun n ω => M 0 ω/σ n) atTop (0 : Ω → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    simpa only [Pi.sub_apply,Pi.zero_apply,sub_zero] using
      martingaleClt_initial_value_L2_tendsto P (M 0) (hL2 0) σ hσ
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ id hcenter _
    (fun n => (((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable.div_const _).aemeasurable)
  have he : (fun n ω => M 0 ω/σ n) =
      (fun n ω => M n ω/σ n) - (fun n ω => (M n ω-M 0 ω)/σ n) := by
    funext n ω
    simp only [Pi.sub_apply]
    ring
  rwa [← he]

end ProSto.Martingales
