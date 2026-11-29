import ProSto.Brownian.DonskerBlockClt
import ProSto.Brownian.DonskerBlockVectors
import ProSto.Brownian.DonskerIndependentJointLimit
import Mathlib.Probability.BrownianMotion.Basic

/-! All finite-dimensional increment limits, following the printed TLC
step on disjoint blocks. The limit is the actual Brownian increment vector,
not a supplied Gaussian covariance or target characteristic-function contract.
-/
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_increment_fdd {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P])
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω' → ℝ)
    (hB : IsBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : StrictMono u) :
    TendstoInDistribution (fun n ω => toLp 2 (fun i : Fin k =>
      donskerBlockSum X n (u i.castSucc) (u i.succ) ω / Real.sqrt ((n : ℝ)*Var[X 0; P])))
      atTop (fun ω => toLp 2 (fun i : Fin k => B (u i.succ) ω - B (u i.castSucc) ω))
        (fun _ => P) Q := by
  apply donsker_independent_joint_limit P Q _ _
    (fun n => donsker_increment_row_independent P X hm hi heq u hu.monotone (Var[X 0; P]) n)
    (hB.toIsPreBrownianReal.hasIndepIncrements k u hu.monotone)
  intro i
  have hst : u i.castSucc < u i.succ := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hl := hB.toIsPreBrownianReal.hasLaw_sub (u i.succ) (u i.castSucc)
  have htime : nndist (u i.succ : ℝ) (u i.castSucc : ℝ) = u i.succ - u i.castSucc := by
    apply NNReal.eq
    have hR : (u i.castSucc : ℝ) ≤ (u i.succ : ℝ) := hst.le
    rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst.le, abs_of_nonneg (sub_nonneg.mpr hR)]
  change HasLaw (fun ω => B (u i.succ) ω - B (u i.castSucc) ω)
    (gaussianReal 0 (nndist (u i.succ : ℝ) (u i.castSucc : ℝ))) Q at hl
  rw [htime] at hl
  exact ProSto.Markov.sourceDistribution_retarget_law P (gaussianReal 0 (u i.succ-u i.castSucc)) Q _ id
    (fun ω => B (u i.succ) ω - B (u i.castSucc) ω)
    (donsker_block_clt P X hm hi heq hL2 hc hv _ _ hst)
    ((hBm _).sub (hBm _)).aemeasurable
    (by simpa only [Measure.map_id] using hl.map_eq.symm)

end ProSto.Brownian
