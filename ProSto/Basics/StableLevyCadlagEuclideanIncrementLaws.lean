import ProSto.Basics.StableLevyCadlagDenseIncrementConvergence
import ProSto.Basics.StableLevyCadlagDenseEuclideanLaws
import ProSto.Basics.StableLevyFiniteIncrementVectorContinuity

/-! Actual joint increment laws at every real ordered observation grid,
recovered from dense-coordinate laws and the proved càdlàg paths. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_euclidean_increment_law (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    HasLaw (fun z : ℕ → ℝ => toLp 2 (fun j : Fin k =>
      stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.succ) z-
      stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.castSucc) z))
      ((stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v).map (toLp 2))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let Y := stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0
  have hm (t : ℝ≥0) : Measurable (Y t) := stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu t
  refine ⟨((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp
    (measurable_pi_iff.mpr (fun j => (hm _).sub (hm _)))).aemeasurable,Measure.ext_of_charFun ?_⟩
  funext θ
  have hconv := (stableLevyCadlagProcess_dense_increment_convergence α p hα hα2 hp0 hp1 u hu0 hu v).tendsto_charFun θ
  have hlaw := stableLevyCadlagProcess_dense_euclidean_laws_eventually α p hα hα2 hp0 hp1 u hu0 hu v hv
  have heq : ∀ᶠ n in atTop,
      charFun (P.map (fun z => toLp 2 (fun j : Fin k =>
        Y (u (stableLevyDenseRightApprox u hu (v j.succ) n)) z-
        Y (u (stableLevyDenseRightApprox u hu (v j.castSucc) n)) z))) θ =
      charFun ((stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1
        (fun j => u (stableLevyDenseRightApprox u hu (v j) n))).map (toLp 2)) θ := by
    filter_upwards [hlaw] with n hn
    exact congrArg (fun μ => charFun μ θ) hn.map_eq
  have htarget := stableLevyFiniteIncrementLaw_characteristic_tendsto α p hα hα2 hp0 hp1
    (fun n (j : Fin k) => u (stableLevyDenseRightApprox u hu (v j.succ) n)-
      u (stableLevyDenseRightApprox u hu (v j.castSucc) n))
    (fun j => v j.succ-v j.castSucc)
    (fun j => (stableLevyDenseRightApprox_time_tendsto u hu (v j.succ)).sub
      (stableLevyDenseRightApprox_time_tendsto u hu (v j.castSucc))) θ
  have htarget' := htarget.congr' (heq.mono (fun n hn => hn.symm))
  exact tendsto_nhds_unique hconv htarget'

end ProSto.Basics
