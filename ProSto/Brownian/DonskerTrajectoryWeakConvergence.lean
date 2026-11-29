import ProSto.Brownian.DonskerTrajectoryTightness
import ProSto.Brownian.DonskerArbitraryFiniteDimensional
import ProSto.Brownian.DonskerTightFiniteWeakLimit
import ProSto.Brownian.DonskerWienerTarget

/-! Genuine weak convergence of the original interpolated trajectory laws
in `C(ℝ₊,ℝ)` with its compact-open topology. TLC finite evaluations and
actual tightness have both been derived before this final assembly. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_trajectory_weak_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P]) :
    Tendsto (donskerTrajectoryLaw P X hm (Var[X 0; P])) atTop
      (𝓝 donskerWienerMeasure.toProbabilityMeasure) := by
  apply donsker_weak_limit_of_tight_finite_evaluations
    (donskerTrajectoryLaw P X hm (Var[X 0; P])) donskerWienerMeasure.toProbabilityMeasure
    (donsker_trajectory_laws_tight P X hm hi heq hL2 hc (Var[X 0; P]) hv)
  intro I
  have hfd := donsker_arbitrary_finite_dimensional_limit P X hm hi heq hL2 hc hv
    donskerWienerMeasure (fun t (w : C(ℝ≥0, ℝ)) => w t) donskerWiener_isBrownian
    (fun t => ContinuousMap.measurable_eval t) (fun i : I => i.val)
  apply hfd.tendsto.congr'
  filter_upwards [] with n
  apply Subtype.ext
  change P.map (fun ω => WithLp.toLp 2 (fun i : I => donskerWalk X (Var[X 0; P]) n i.val ω)) =
    (P.map (donskerPath X (Var[X 0; P]) n)).map (donskerFiniteEvaluation I)
  rw [Measure.map_map (donskerFiniteEvaluation_continuous I).measurable
    (donskerPath_measurable X hm (Var[X 0; P]) n)]
  rfl

end ProSto.Brownian
