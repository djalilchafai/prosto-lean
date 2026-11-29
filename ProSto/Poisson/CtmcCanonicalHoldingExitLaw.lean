import ProSto.Poisson.CtmcActualEmbeddedRestart
import ProSto.Poisson.SourcePoissonCanonicalClock

/-! The printed geometric-exponential mixture, jointly with the independent
exit destination. Canonical laws here are derived images of the original
stopped chain and original shifted waiting array, not endpoint premises. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

def sourceCtmcGeometricSumMap (p : ℕ × (ℕ → ℝ)) : ℝ :=
  sourcePoissonArrival p.2 (p.1+1)

theorem sourceCtmcGeometricSumMap_measurable : Measurable sourceCtmcGeometricSumMap := by
  have hm : Measurable (fun p : (ℕ → ℝ) × ℕ => sourcePoissonArrival p.1 (p.2+1)) :=
    measurable_from_prod_countable_left (fun n => measurable_sourcePoissonArrival (n+1))
  exact hm.comp measurable_swap

theorem sourceCtmcGeometricSumMap_law (p : unitInterval) (hp : p ≠ 0)
    (rate : ℝ) (hr : 0 < rate) :
    HasLaw sourceCtmcGeometricSumMap (expMeasure ((p : ℝ)*rate))
      ((geometricMeasure p).prod (sourcePoissonWaitLaw rate)) := by
  let W := sourcePoissonWaitLaw rate
  let μ := (geometricMeasure p).prod W
  letI := sourcePoissonWaitLaw_isProbability rate hr
  have hrow : HasLaw (Prod.snd : ℕ × (ℕ → ℝ) → (ℕ → ℝ)) W μ :=
    measurePreserving_snd.hasLaw
  have hcoord (i : ℕ) : HasLaw (fun q : ℕ × (ℕ → ℝ) => q.2 i) (expMeasure rate) μ :=
    (sourcePoissonWaitLaw_coordinate_law rate hr i).comp hrow
  have hind : iIndepFun (fun i (q : ℕ × (ℕ → ℝ)) => q.2 i) μ :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord measurable_snd.aemeasurable).mpr hrow
  exact hasLaw_geometric_sum_iid_exponentials μ (fun i q => q.2 i) Prod.fst p rate hp hr
    hind hcoord (fun i => (measurable_pi_apply i).comp measurable_snd)
    measurePreserving_fst.hasLaw (indepFun_prod measurable_id measurable_id) measurable_fst

/-- Reorder a triple product from ((a,b),c) to ((a,c),b). -/
theorem sourceCtmc_shuffle_three_preserving
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun q : (A × B) × C => ((q.1.1,q.2),q.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have hi : MeasurePreserving (id : A → A) μ μ := ⟨measurable_id, Measure.map_id⟩
  have hswap : MeasurePreserving (Prod.swap : B × C → C × B) (ν.prod ρ) (ρ.prod ν) :=
    Measure.measurePreserving_swap
  have h1 := measurePreserving_prodAssoc μ ν ρ
  have h2 := hi.prod hswap
  have h3 := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ρ ν)
  exact h3.comp (h2.comp h1)

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcCanonicalHoldingExit (q : (ℕ → E) × (ℕ → ℝ)) : ℝ × E :=
  (sourcePoissonArrival q.2 ((sourceCtmcFirstExitCount q.1).pred+1),
    sourceCtmcFirstExitDestination q.1)

/-- The displayed Gamma/geometric calculation gives the product exponential
holding-time and exit-row law from the actual discrete exit-pair law. -/
theorem sourceCtmcCanonicalHoldingExit_law (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1)
    (rate : ℝ) (hr : 0 < rate) :
    HasLaw sourceCtmcCanonicalHoldingExit
      ((expMeasure ((sourceCtmcExitSuccess K hK x : ℝ)*rate)).prod
        (sourceCtmcDiscreteExitMeasure K x))
      (((canonicalSourceLawFrom K hK x).measure).prod (sourcePoissonWaitLaw rate)) := by
  let L := (canonicalSourceLawFrom K hK x).measure
  let G := geometricMeasure (sourceCtmcExitSuccess K hK x)
  let R := sourceCtmcDiscreteExitMeasure K x
  let W := sourcePoissonWaitLaw rate
  let B : (ℕ → E) → ℕ × E := fun z =>
    ((sourceCtmcFirstExitCount z).pred,sourceCtmcFirstExitDestination z)
  have hB : Measurable B :=
    ((measurable_of_countable Nat.pred).comp sourceCtmcFirstExitCount_measurable).prodMk
      sourceCtmcFirstExitDestination_measurable
  have hBlaw : HasLaw B (G.prod R) L := sourceCtmc_actual_exit_pair_law K hK x hx
  letI := (canonicalSourceLawFrom K hK x).probability
  letI := sourceCtmcDiscreteExitMeasure_probability K hK x hx
  letI := sourcePoissonWaitLaw_isProbability rate hr
  have hm : MeasurePreserving B L (G.prod R) := ⟨hB,hBlaw.map_eq⟩
  have hi : MeasurePreserving (id : (ℕ → ℝ) → (ℕ → ℝ)) W W := ⟨measurable_id,Measure.map_id⟩
  have hs := sourceCtmc_shuffle_three_preserving G R W
  have hstage := hs.comp (hm.prod hi)
  have hsum := sourceCtmcGeometricSumMap_law (sourceCtmcExitSuccess K hK x)
    (sourceCtmcExitSuccess_ne_zero K hK x hx) rate hr
  have hsm : MeasurePreserving sourceCtmcGeometricSumMap (G.prod W)
      (expMeasure ((sourceCtmcExitSuccess K hK x : ℝ)*rate)) :=
    ⟨sourceCtmcGeometricSumMap_measurable,hsum.map_eq⟩
  have hir : MeasurePreserving (id : E → E) R R := ⟨measurable_id,Measure.map_id⟩
  exact ((hsm.prod hir).comp hstage).hasLaw

end ProSto.Poisson
