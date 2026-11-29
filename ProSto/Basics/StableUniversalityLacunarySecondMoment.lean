import ProSto.Basics.StableUniversalityLacunaryLaw
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual infinite second moment of the explicit centered primitive law.
No stable-domain or convergence statement is assumed or claimed here. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Basics

lemma stableUniversalityWeight_atom_sq_tendsto :
    Tendsto (fun k => stableUniversalityWeight k*stableUniversalityAtom k^2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [stableUniversalityTail_atom_sq_tendsto.eventually_ge_atTop (2*b),
    stableUniversalityTail_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1/2))] with k hk hq
  have he : stableUniversalityWeight k*stableUniversalityAtom k^2 =
      (1-stableUniversalityTail k)*(stableUniversalityTail k*stableUniversalityAtom k^2) := by
    rw [stableUniversalityWeight,stableUniversalityTail_succ]
    ring
  rw [he]
  nlinarith [mul_nonneg (stableUniversalityTail_pos k).le (sq_nonneg (stableUniversalityAtom k))]

lemma stableUniversalityPositiveLaw_not_integrable_sq :
    ¬ Integrable (fun x : ℝ => x^2) stableUniversalityPositiveLaw := by
  intro hi
  have hs := (integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)).mp hi
  simp_rw [ENNReal.toReal_ofReal (stableUniversalityMass_nonneg _)] at hs
  have ht := ((summable_nat_add_iff 1).mpr hs).tendsto_atTop_zero
  change Tendsto (fun k => stableUniversalityWeight k*‖stableUniversalityAtom k^2‖) atTop (𝓝 0) at ht
  simp only [Real.norm_eq_abs,abs_pow,sq_abs] at ht
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))).and
    (stableUniversalityWeight_atom_sq_tendsto.eventually_gt_atTop 1)).exists
  linarith

lemma stableUniversalityLacunaryLaw_not_integrable_sq :
    ¬ Integrable (fun x : ℝ => x^2) stableUniversalityLacunaryLaw := by
  intro hi
  have hp := hi.left_of_add_measure
  change Integrable (fun x : ℝ => x^2) (((↑(1/2 : ℝ≥0)) : ℝ≥0∞) • stableUniversalityPositiveLaw) at hp
  exact stableUniversalityPositiveLaw_not_integrable_sq
    ((integrable_smul_measure (c := ((↑(1/2 : ℝ≥0)) : ℝ≥0∞)) (by norm_num) (by simp)).mp hp)

lemma stableUniversalityLacunaryLaw_second_moment_infinite :
    (∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂stableUniversalityLacunaryLaw)=⊤ := by
  by_contra hn
  apply stableUniversalityLacunaryLaw_not_integrable_sq
  refine ⟨by fun_prop, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x : ℝ => sq_nonneg x))).mpr
    (lt_top_iff_ne_top.mpr hn)

end ProSto.Basics
