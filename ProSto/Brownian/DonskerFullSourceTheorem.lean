import ProSto.Brownian.DonskerTrajectoryWeakConvergence

/-! Full finite-variance Donsker remark, `ch-brownien.tex:167–193`.
`X 0` is the printed `X₁`. All trajectories are the literal polygonal
interpolations on the original probability space. The proof first derives
finite-dimensional limits by TLC, then tightness by centered bounded
truncation and fourth-moment estimates for those truncations, and finally
weak convergence on continuous paths with their compact-open topology.
No fourth moment of the original variables is required. The subsequent
infinite-variance/stable-process prose is outside this theorem's scope.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_full_source_theorem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P]) :
    (∀ n t ω, donskerWalk X (Var[X 0; P]) n t ω =
      ((∑ k ∈ Finset.range ⌊(n : ℝ)*(t : ℝ)⌋₊, X k ω) +
        ((n : ℝ)*(t : ℝ) - ⌊(n : ℝ)*(t : ℝ)⌋₊) * X ⌊(n : ℝ)*(t : ℝ)⌋₊ ω) /
        Real.sqrt ((n : ℝ)*Var[X 0; P])) ∧
    (∀ n ω, Continuous (fun t => donskerWalk X (Var[X 0; P]) n t ω)) ∧
    (∀ n, Measurable (donskerPath X (Var[X 0; P]) n)) ∧
    IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) donskerWienerMeasure ∧
    (∀ (k : ℕ) (t : Fin k → ℝ≥0), TendstoInDistribution
      (fun n ω => WithLp.toLp 2 (fun i => donskerWalk X (Var[X 0; P]) n (t i) ω))
      atTop (fun w : C(ℝ≥0, ℝ) => WithLp.toLp 2 (fun i => w (t i)))
      (fun _ => P) donskerWienerMeasure) ∧
    (IsTightMeasureSet (Set.range (fun n =>
      (donskerTrajectoryLaw P X hm (Var[X 0; P]) n : Measure C(ℝ≥0, ℝ))))) ∧
    ((inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w t) inferInstance) ∧
    Tendsto (donskerTrajectoryLaw P X hm (Var[X 0; P])) atTop
      (𝓝 donskerWienerMeasure.toProbabilityMeasure) := by
  have hfd := fun (k : ℕ) (t : Fin k → ℝ≥0) =>
    donsker_arbitrary_finite_dimensional_limit P X hm hi heq hL2 hc hv
      donskerWienerMeasure (fun t (w : C(ℝ≥0, ℝ)) => w t)
      donskerWiener_isBrownian (fun t => ContinuousMap.measurable_eval t) t
  have ht := donsker_trajectory_laws_tight P X hm hi heq hL2 hc (Var[X 0; P]) hv
  exact ⟨donskerWalk_formula X _, donskerWalk_continuous X _,
    donskerPath_measurable X hm _, donskerWiener_isBrownian, hfd, ht,
    donskerPath_cylindrical_eq_borel,
    donsker_trajectory_weak_convergence P X hm hi heq hL2 hc hv⟩

end ProSto.Brownian
