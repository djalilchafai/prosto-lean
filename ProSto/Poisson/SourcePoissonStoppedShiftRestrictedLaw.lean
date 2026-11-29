import ProSto.Poisson.SourcePoissonDyadicShiftFactorization
import ProSto.Poisson.PoissonStoppedShiftDyadicLimit
import ProSto.Poisson.PoissonDiscreteLawDominatedLimit
import Mathlib.MeasureTheory.Constructions.Projective

/-! Source `strong:markov:pp`: dominated convergence at finite coordinates,
then cylinder uniqueness, gives the entire actual post-T increment law
jointly with every event in the literal source stopping sigma-algebra.
No almost-sure finiteness assumption is imposed on T. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_stopped_shift_restricted_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A) :
    (P.restrict (A ∩ {ω | T ω < ∞})).map (sourcePoissonStoppedShift E T) =
      P (A ∩ {ω | T ω < ∞}) • sourcePoissonProcessLaw rate := by
  classical
  let H := A ∩ {ω | T ω < ∞}
  let f := sourcePoissonStoppedShift E T
  let fn := fun n => sourcePoissonStoppedShift E (poissonStoppingDyadic T n)
  have hTm : Measurable T := hT.measurable'
  have hH : MeasurableSet H := hA.1.inter (measurableSet_lt hTm measurable_const)
  have hf : Measurable f := measurable_sourcePoissonStoppedShift E hE T hTm
  have hfn (n : ℕ) : Measurable (fn n) := measurable_sourcePoissonStoppedShift E hE _
    (poissonStoppingDyadic_isStoppingTime (sourcePoissonNaturalFiltration E hE) T hT n).measurable'
  have hgrid (n : ℕ) : (P.restrict H).map (fn n) = P H • sourcePoissonProcessLaw rate :=
    sourcePoisson_dyadic_shift_factorization P E hE rate hr hlaw hind T hT A hA n
  apply IsProjectiveLimit.unique
    (P := fun I : Finset ℝ≥0 => ((P.restrict H).map f).map I.restrict) (fun _ => rfl)
  intro I
  have hrest : Measurable (I.restrict : (ℝ≥0 → ℕ) → (I → ℕ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hlim : ∀ᵐ ω ∂P.restrict H,
      Tendsto (fun n => I.restrict (fn n ω)) atTop (𝓝 (I.restrict (f ω))) := by
    filter_upwards [ae_restrict_mem hH] with ω hω
    apply tendsto_pi_nhds.mpr
    intro i
    exact sourcePoisson_stopped_shift_dyadic_tendsto E T ω hω.2 i.val
  have hm := poisson_discrete_map_law_of_dominated_limit (B := I → ℕ) (P.restrict H)
    ((P H • sourcePoissonProcessLaw rate).map I.restrict)
    (fun ω => I.restrict (f ω)) (fun n ω => I.restrict (fn n ω)) (hrest.comp hf)
    (fun n => hrest.comp (hfn n)) hlim (fun n => by
      change (P.restrict H).map (I.restrict ∘ fn n) = _
      rw [← Measure.map_map hrest (hfn n), hgrid n])
  change (P H • sourcePoissonProcessLaw rate).map I.restrict = ((P.restrict H).map f).map I.restrict
  rw [Measure.map_map hrest hf]
  exact hm.symm

end ProSto.Poisson
