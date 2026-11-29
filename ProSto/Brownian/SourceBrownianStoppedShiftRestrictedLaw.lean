import ProSto.Brownian.SourceBrownianDyadicShiftFactorization
import ProSto.Brownian.BrownianContinuousLawDominatedLimit
import Mathlib.MeasureTheory.Constructions.Projective

/-! Source `strong:markov:bm`: the printed continuous finite-coordinate limit
and bounded-continuous dominated convergence, then whole-path cylinder
uniqueness. No almost-sure finiteness or whole-path Markov premise is added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

theorem filtered_stationary_stopped_shift_restricted_law
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → V) (hadapt : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (ν : ℝ≥0 → Measure V)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P)
    (hlaw : ∀ s t, s ≤ t → P.map (fun ω => B t ω-B s ω) = ν (t-s))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma F T hT] A) :
    (P.restrict (A ∩ {ω | T ω < ∞})).map (sourceBrownianStoppedShift B T) =
      P (A ∩ {ω | T ω < ∞}) • P.map (sourceBrownianDeterministicShift B 0) := by
  let H := A ∩ {ω | T ω < ∞}
  let f := sourceBrownianStoppedShift B T
  let fn := fun n => sourceBrownianStoppedShift B (poissonStoppingDyadic T n)
  have hB (t : ℝ≥0) : Measurable (B t) := (hadapt t).mono (F.le t) le_rfl
  have hTm : Measurable T := hT.measurable'
  have hf : AEMeasurable f P := sourceBrownianStoppedShift_aemeasurable P B hB hc T hTm
  have hfn (n : ℕ) : Measurable (fn n) := by
    have hm := sourceBrownianStoppedFuture_dyadic_measurable B hB T hTm n
    exact Measurable.of_eval fun t => ((measurable_pi_apply t).comp hm).sub
      ((measurable_pi_apply 0).comp hm)
  have hgrid (n : ℕ) : (P.restrict H).map (fn n) =
      P H • P.map (sourceBrownianDeterministicShift B 0) :=
    filtered_stationary_dyadic_shift_factorization P F B hadapt ν hind hlaw T hT A hA n
  apply IsProjectiveLimit.unique
    (P := fun I : Finset ℝ≥0 => ((P.restrict H).map f).map I.restrict) (fun _ => rfl)
  intro I
  have hrest : Measurable (I.restrict : (ℝ≥0 → V) → (I → V)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hlim : ∀ᵐ ω ∂P.restrict H,
      Tendsto (fun n => I.restrict (fn n ω)) atTop (𝓝 (I.restrict (f ω))) := by
    filter_upwards [ae_restrict_of_ae hc] with ω hω
    apply tendsto_pi_nhds.mpr
    intro i
    exact sourceBrownianStoppedShift_dyadic_tendsto B T ω hω i.val
  have hm := brownian_continuous_map_law_of_dominated_limit (P.restrict H)
    ((P H • P.map (sourceBrownianDeterministicShift B 0)).map I.restrict)
    (fun ω => I.restrict (f ω)) (fun n ω => I.restrict (fn n ω))
    (hrest.comp_aemeasurable hf.restrict)
    (fun n => (hrest.comp (hfn n)).aemeasurable) hlim (fun n => by
      change (P.restrict H).map (I.restrict ∘ fn n) = _
      rw [← Measure.map_map hrest (hfn n), hgrid n])
  change (P H • P.map (sourceBrownianDeterministicShift B 0)).map I.restrict =
    ((P.restrict H).map f).map I.restrict
  rw [hrest.aemeasurable.map_map_of_aemeasurable hf.restrict]
  exact hm.symm

end ProSto.Brownian
