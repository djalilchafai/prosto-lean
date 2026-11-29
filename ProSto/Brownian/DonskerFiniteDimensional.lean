import ProSto.Brownian.DonskerPartialFiniteDimensional
import ProSto.Brownian.DonskerInterpolationRemainder
import ProSto.Brownian.DonskerFiniteL2Remainders

/-! The complete finite-dimensional conclusion of the Donsker remark,
for the literal interpolated walk on its original probability space. This
is the TLC stage only; trajectory tightness/weak convergence is separate.
-/
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_finite_dimensional_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P])
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω' → ℝ)
    (hB : IsBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : StrictMono u) (hu0 : u 0 = 0) :
    TendstoInDistribution
      (fun n ω => toLp 2 (fun i : Fin k => donskerWalk X (Var[X 0; P]) n (u i.succ) ω))
      atTop (fun ω => toLp 2 (fun i : Fin k => B (u i.succ) ω)) (fun _ => P) Q := by
  let Z := fun n ω => toLp 2 (fun i : Fin k =>
    (∑ j ∈ Finset.range (donskerFloorClock n (u i.succ)), X j ω) /
      Real.sqrt ((n : ℝ)*Var[X 0; P]))
  let Y := fun n ω => toLp 2 (fun i : Fin k => donskerWalk X (Var[X 0; P]) n (u i.succ) ω)
  let R := fun n (i : Fin k) ω => donskerWalk X (Var[X 0; P]) n (u i.succ) ω -
    (∑ j ∈ Finset.range (donskerFloorClock n (u i.succ)), X j ω) /
      Real.sqrt ((n : ℝ)*Var[X 0; P])
  have hRm (n : ℕ) (i : Fin k) : Measurable (R n i) :=
    (donskerWalk_measurable X hm _ n _).sub
      ((Finset.measurable_sum _ (fun j _ => hm j)).div_const _)
  have hRL := donsker_finite_L2_remainders P R hRm (fun i =>
    donsker_interpolation_remainder_L2 P X heq hL2 (Var[X 0; P]) hv (u i.succ))
  have hp : TendstoInMeasure P (Y-Z) atTop (0 : Ω → EuclideanSpace ℝ (Fin k)) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    apply hRL.congr'
    filter_upwards [] with n
    change eLpNorm (fun ω => toLp 2 (fun i => R n i ω)) 2 P = eLpNorm _ 2 P
    congr 1
    funext ω
    ext i
    simp only [Y, Z, R, Pi.sub_apply, Pi.zero_apply, sub_zero, PiLp.sub_apply, PiLp.toLp_apply]
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y _
    (donsker_partial_fdd P X hm hi heq hL2 hc hv Q B hB hBm u hu hu0) hp
    (fun n => (by fun_prop : Measurable (toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i => (donskerWalk_measurable X hm _ n _).aemeasurable))

end ProSto.Brownian
