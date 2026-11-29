import ProSto.Markov.CanonicalReturnProbabilityGreen

/-! Weighted first-hit strong Markov derived on the actual constructed chain,
for `MarkovGH`(iii), ch-markov.tex:738–794. Fiber disintegration at the actual
stopping time supplies the discount weight; no weighted Markov contract is
assumed. -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The shifted law restricted to a specified finite first-hit fiber. -/
theorem canonicalSourceLawFrom_firstHitFiber_integral [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (x y : E) (t : ℕ) (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω in {ω | actualFirstReturn y ω = some t},
      f (pathShiftAtFirstHit (actualFirstReturn y) ω)
      ∂(canonicalSourceLawFrom K hK x).measure) =
    (canonicalSourceLawFrom K hK x).measure {ω | actualFirstReturn y ω = some t} *
      ∫⁻ ω, f ω ∂(canonicalSourceLawFrom K hK y).measure := by
  let P := fun z => (canonicalSourceLawFrom K hK z).measure
  let T := actualPositiveHitTime y
  have hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T :=
    actualPositiveHitTime_isStoppingTime y
  let A := {ω : ℕ → E | T ω = (t : WithTop ℕ)}
  have hA : MeasurableSet[hT.measurableSpace] A := hT.measurableSet_eq' _
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  have hAeq : A = {ω | actualFirstReturn y ω = some t} := by
    ext ω
    cases h : actualFirstReturn y ω <;> simp [A, T, actualPositiveHitTime, h]
  have hEndpoint : constructCmStoppedAtEndpoint T A y = A := by
    apply Set.inter_eq_left.mpr
    intro ω hω
    have ht : actualFirstReturn y ω = some t := by rw [hAeq] at hω; exact hω
    have hfirst := actualFirstReturn_isFirstHitFamily y ω
    simp only [IsFirstHitTime, ht] at hfirst
    simp [constructCmFiniteStoppedEndpoint, T, actualPositiveHitTime, ht,
      constructCmRandomTimeShift, hfirst.2.1]
  let shift := constructCmRandomTimeShift T y
  have hShift : Measurable shift := measurable_constructCmRandomTimeShift T hT y
  have hRestart : ProSto.Poisson.nonExplosionConstructCmPathLaw
      (constructCmPointInitialLaw y) (constructCmPointInitialLaw_sum y) K hK x = P y :=
    (canonicalSourceLaw_measure_default_independent
      (constructCmPointInitialLaw y) (constructCmPointInitialLaw_sum y) K hK y x).symm
  have hMap := constructCmGeneralStoppingTime_shiftedPathMeasure
    (canonicalSourceLawFrom K hK x).initialLaw (canonicalSourceLawFrom K hK x).initialLaw_sum
    K hK x y T hT A hA
  rw [hEndpoint, hRestart] at hMap
  change Measure.map shift ((P x).restrict A) = (P x) A • P y at hMap
  have hfMap : AEMeasurable f (Measure.map shift ((P x).restrict A)) := by
    rw [hMap]
    exact hf.aemeasurable.mono_ac Measure.smul_absolutelyContinuous
  rw [← hAeq]
  change (∫⁻ ω in A, f (pathShiftAtFirstHit (actualFirstReturn y) ω) ∂P x) = _
  calc
    _ = ∫⁻ ω in A, f (shift ω) ∂P x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hAm] with ω hω
      have ht : actualFirstReturn y ω = some t := by rw [hAeq] at hω; exact hω
      have heq : pathShiftAtFirstHit (actualFirstReturn y) ω = shift ω := by
        funext k
        simp [pathShiftAtFirstHit, shift, T, constructCmRandomTimeShift, actualPositiveHitTime, ht]
      rw [heq]
    _ = ∫⁻ ω, f ω ∂Measure.map shift ((P x).restrict A) :=
      (lintegral_map' hfMap hShift.aemeasurable).symm
    _ = (P x) A * ∫⁻ ω, f ω ∂P y := by rw [hMap, lintegral_smul_measure, smul_eq_mul]

/-- The genuine chain satisfies the discounted first-hit Markov interface for
all nonnegative path observables; countable fiber summation supplies the weight. -/
theorem canonicalSourceLawFrom_strongMarkovLaplaceAtActualFirstHit [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) :
    StrongMarkovLaplaceAtFirstHit (fun z => (canonicalSourceLawFrom K hK z).measure)
      (actualFirstReturn (E := E)) := by
  classical
  intro x y lam f hf
  let P := fun z => (canonicalSourceLawFrom K hK z).measure
  let F := fun t : ℕ => {ω : ℕ → E | actualFirstReturn y ω = some t}
  have hF (t : ℕ) : MeasurableSet (F t) :=
    measurable_firstHitFiber _ actualFirstReturn_isFirstHitFamily y t
  have hPath : Measurable (pathShiftAtFirstHit (actualFirstReturn y)) :=
    measurable_pathShiftAtFirstHit_path _ actualFirstReturn_isFirstHitFamily y
  have hWeight : firstHitLaplaceWeight (actualFirstReturn y) lam =
      fun ω => ∑' t : ℕ, (F t).indicator (fun _ => laplaceWeight lam t) ω := by
    funext ω
    simp only [firstHitLaplaceWeight, Set.indicator, F, Set.mem_ofPred_eq]
  have hProduct : (fun ω => firstHitLaplaceWeight (actualFirstReturn y) lam ω *
      f (pathShiftAtFirstHit (actualFirstReturn y) ω)) =
      fun ω => ∑' t : ℕ, laplaceWeight lam t *
        (F t).indicator (fun ω => f (pathShiftAtFirstHit (actualFirstReturn y) ω)) ω := by
    funext ω
    rw [firstHitLaplaceWeight, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro t
    by_cases ht : actualFirstReturn y ω = some t <;> simp [F, Set.indicator, ht]
  change (∫⁻ ω, firstHitLaplaceWeight (actualFirstReturn y) lam ω *
    f (pathShiftAtFirstHit (actualFirstReturn y) ω) ∂P x) = _
  have hMeas (t : ℕ) : Measurable (fun ω => laplaceWeight lam t *
      (F t).indicator (fun ω => f (pathShiftAtFirstHit (actualFirstReturn y) ω)) ω) :=
    measurable_const.mul ((hf.comp hPath).indicator (hF t))
  rw [hProduct, lintegral_tsum (fun t => (hMeas t).aemeasurable)]
  have hInt (t : ℕ) : (∫⁻ ω, laplaceWeight lam t *
      (F t).indicator (fun ω => f (pathShiftAtFirstHit (actualFirstReturn y) ω)) ω ∂P x) =
      laplaceWeight lam t * ((P x) (F t) * ∫⁻ ω, f ω ∂P y) := by
    rw [lintegral_const_mul _ (show Measurable (fun ω =>
      (F t).indicator (fun ω => f (pathShiftAtFirstHit (actualFirstReturn y) ω)) ω) from
      (hf.comp hPath).indicator (hF t)), lintegral_indicator (hF t)]
    exact congrArg (fun a => laplaceWeight lam t * a)
      (canonicalSourceLawFrom_firstHitFiber_integral K hK x y t f hf)
  simp_rw [hInt]
  have hW : (∫⁻ ω, firstHitLaplaceWeight (actualFirstReturn y) lam ω ∂P x) =
      ∑' t : ℕ, laplaceWeight lam t * (P x) (F t) := by
    rw [hWeight, lintegral_tsum (fun t => (measurable_const.indicator (hF t)).aemeasurable)]
    simp only [lintegral_indicator (hF _), lintegral_const, Measure.restrict_apply_univ]
  rw [hW, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro t
  rw [mul_assoc]

end ProSto.Markov
