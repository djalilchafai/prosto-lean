import ProSto.Brownian.BmFourierLaplaceGaussianTests
import ProSto.Brownian.GaussianVectorNaturalPastIndependence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-! The original finite Gaussian independent increments imply independence
of a future increment from the whole natural past. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownian_independent_increments_natural
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance)
      ((Filtration.natural B (fun r => (hm r).stronglyMeasurable)) s) P := by
  have hvec (r : ℝ≥0) : HasGaussianLaw (B r) P := by
    have hh : HasLaw (B r) (sourceBrownianGaussian d r) P := by
      have h := hl 0 r bot_le
      simp only [tsub_zero] at h
      apply h.congr
      filter_upwards [h0] with ω hω
      simp [hω]
    exact hh.hasGaussianLaw
  have hG : IsGaussianProcess B P := hi.isGaussianProcess hvec h0
  have hmem (r : ℝ≥0) (i : Fin d) : MemLp (fun ω => B r ω i) 2 P := (hvec r).eval i |>.memLp_two
  apply gaussian_vector_process_increment_indep_natural P d B hm hG s t
  intro i j u
  have hc (r : ℝ≥0) (hur : u.val ≤ r) :
      covariance (fun ω => B r ω i-B u.val ω i) (fun ω => B u.val ω j) P=0 := by
    have hh := (hi.indepFun_eval_sub (r := 0) (s := u.val) (t := r) bot_le hur h0).symm
    have he : IndepFun (fun ω => B r ω i-B u.val ω i) (fun ω => B u.val ω j) P :=
      hh.comp (φ := fun x : Fin d → ℝ => x i) (ψ := fun x : Fin d → ℝ => x j)
        (measurable_pi_apply i) (measurable_pi_apply j)
    exact he.covariance_eq_zero ((hmem r i).sub (hmem u.val i)) (hmem u.val j)
  have he : (fun ω => B t ω i-B s ω i) =
      (fun ω => (B t ω i-B u.val ω i)-(B s ω i-B u.val ω i)) := by
    funext ω
    ring
  rw [he]
  calc
    _ = covariance (fun ω => B t ω i-B u.val ω i) (fun ω => B u.val ω j) P-
        covariance (fun ω => B s ω i-B u.val ω i) (fun ω => B u.val ω j) P :=
      covariance_sub_left ((hmem t i).sub (hmem u.val i))
        ((hmem s i).sub (hmem u.val i)) (hmem u.val j)
    _ = 0 := by rw [hc t (u.prop.trans hst), hc s u.prop, sub_self]

end ProSto.Brownian
