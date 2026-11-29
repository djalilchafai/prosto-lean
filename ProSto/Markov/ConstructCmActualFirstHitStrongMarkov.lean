import ProSto.Markov.ActualPositiveHitStoppingTime

/-!
# Strong Markov at the actual positive first hit

Source: `ch-markov.tex:MarkovGH` first-hit proof, used by the transient branch
of `inv-irr`. The actual positive hit is a natural-filtration stopping time.
The established general stopping-time shifted-measure theorem is applied to
it; the endpoint condition is automatic, and changing the canonical fallback
state leaves the restarted law unchanged. This proves the strong-Markov
functional interface itself from stochastic K, rather than assuming it.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The genuine constructed chain satisfies strong Markov at its actual
first positive hitting times, for arbitrary AE measurable nonnegative path
functionals, including when the hitting probability is zero. -/
theorem canonicalSourceLawFrom_strongMarkovAtActualFirstHit [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) :
    StrongMarkovAtFirstHit (fun x => (canonicalSourceLawFrom K hK x).measure)
      (actualFirstReturn (E := E)) := by
  intro x y f hf
  let P := fun z => (canonicalSourceLawFrom K hK z).measure
  let T := actualPositiveHitTime y
  let H := constructCmStoppedAtEndpoint T Set.univ y
  let shift := constructCmRandomTimeShift T y
  have hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T :=
    actualPositiveHitTime_isStoppingTime y
  have hShift : Measurable shift := measurable_constructCmRandomTimeShift T hT y
  have hH : MeasurableSet H := MeasurableSet.univ.inter
    (hT.measurableSpace_le _ (measurableSet_constructCmFiniteStoppedEndpoint T hT y))
  have hEndpoint : H = {ω : ℕ → E | (actualFirstReturn y ω).isSome} :=
    actualPositiveHitTime_endpoint_eq_hit y
  have hRestart : ProSto.Poisson.nonExplosionConstructCmPathLaw
      (constructCmPointInitialLaw y) (constructCmPointInitialLaw_sum y) K hK x = P y := by
    exact (canonicalSourceLaw_measure_default_independent
      (constructCmPointInitialLaw y) (constructCmPointInitialLaw_sum y) K hK y x).symm
  have hMap := constructCmGeneralStoppingTime_shiftedPathMeasure
    (canonicalSourceLawFrom K hK x).initialLaw (canonicalSourceLawFrom K hK x).initialLaw_sum
    K hK x y T hT Set.univ MeasurableSet.univ
  rw [hRestart] at hMap
  change Measure.map shift ((P x).restrict H) = (P x) H • P y at hMap
  have hfMap : AEMeasurable f (Measure.map shift ((P x).restrict H)) := by
    rw [hMap]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  have hIntegrand : (fun ω : ℕ → E => if (actualFirstReturn y ω).isSome then
      f (pathShiftAtFirstHit (actualFirstReturn y) ω) else 0) =
      H.indicator (fun ω => f (shift ω)) := by
    rw [hEndpoint]
    funext ω
    cases h : actualFirstReturn y ω with
    | none => simp [Set.indicator, h]
    | some t =>
      have hpath : pathShiftAtFirstHit (actualFirstReturn y) ω = shift ω := by
        funext k
        simp [pathShiftAtFirstHit, shift, T, constructCmRandomTimeShift,
          actualPositiveHitTime, h]
      simp [Set.indicator, h, hpath]
  change (∫⁻ ω, if (actualFirstReturn y ω).isSome then
      f (pathShiftAtFirstHit (actualFirstReturn y) ω) else 0 ∂P x) = _
  rw [hIntegrand, lintegral_indicator hH]
  calc
    (∫⁻ ω in H, f (shift ω) ∂P x) =
        ∫⁻ ω, f ω ∂Measure.map shift ((P x).restrict H) :=
      (lintegral_map' hfMap hShift.aemeasurable).symm
    _ = ∫⁻ ω, f ω ∂((P x) H • P y) := by rw [hMap]
    _ = (P x) H * ∫⁻ ω, f ω ∂P y := lintegral_smul_measure _ _
    _ = (P x) {ω | (actualFirstReturn y ω).isSome} * ∫⁻ ω, f ω ∂P y := by rw [hEndpoint]

end ProSto.Markov
