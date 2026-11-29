import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.SourceGreenVisitMeans
import ProSto.Markov.DirichletSourcePathControl

/-! The intermediate first-hit expectation identities in the proof of
`MarkovGH`, `ch-markov.tex` lines 763–783. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*}

/-- The path functional shifted to the positive first hit, and zero on paths
where the infinite hitting time has no state to evaluate. -/
def atFiniteFirstHit (y : E) (f : (ℕ → E) → ℝ≥0∞) (p : ℕ → E) : ℝ≥0∞ :=
  if (actualFirstReturn y p).isSome then f (pathShiftAtFirstHit (actualFirstReturn y) p) else 0

/-- A finite positive first passage lands at y, on every path. -/
theorem finitePositivePassage_endpoint_event (y : E) :
    firstHitAtYEvent (actualFirstReturn y) y = {p | actualPositiveHitTime y p < ⊤} := by
  rw [← firstHitIsSome_eq_firstHitAtYEvent _ _ (actualFirstReturn_isFirstHitFamily y)]
  ext p
  cases ht : actualFirstReturn y p <;> simp [actualPositiveHitTime, ht]

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
variable [MeasurableSpace Ω]

/-- Strong Markov at the actual first positive hit, with the shifted
expectation on the original space and the joint endpoint event retained. -/
theorem source_lintegral_atFiniteFirstHit (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0)
    (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, atFiniteFirstHit y f (S.trajectory ω) ∂S.measure) =
      (∫⁻ p, f p ∂(canonicalSourceLawFrom S.transition S.transition_row_sum y).measure) *
      S.measure (S.trajectory ⁻¹' firstHitAtYEvent (actualFirstReturn y) y) := by
  let P := fun z => (canonicalSourceLawFrom S.transition S.transition_row_sum z).measure
  have hmap : S.measure.map S.trajectory = P x := sourceMarkov_pointStart_pathLaw S _ _ x hν rfl
  have hj := firstHitAtYEvent_measurable actualFirstReturn y actualFirstReturn_isFirstHitFamily
  have hF : Measurable (atFiniteFirstHit y f) := by
    have hh : atFiniteFirstHit y f = (fun p =>
        firstHitLaplaceWeight (actualFirstReturn y) 0 p * f (pathShiftAtFirstHit (actualFirstReturn y) p)) := by
      funext p
      rw [firstHitLaplaceWeight_eq_match]
      cases ht : actualFirstReturn y p <;> simp [atFiniteFirstHit, ht, laplaceWeight]
    rw [hh]
    exact measurable_firstHitStrongMarkovIntegrand _ actualFirstReturn_isFirstHitFamily _ 0 _ hf
  rw [← lintegral_map hF S.measurable_trajectory, ← Measure.map_apply S.measurable_trajectory hj, hmap, mul_comm,
    ← firstHitIsSome_eq_firstHitAtYEvent _ _ (actualFirstReturn_isFirstHitFamily y)]
  exact canonicalSourceLawFrom_strongMarkovAtActualFirstHit S.transition S.transition_row_sum x y f hf.aemeasurable

/-- Every displayed expression for the infinite-visit probability, in
source order, including the post-hit integral and the joint endpoint event. -/
theorem source_infiniteVisits_firstHit_steps (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0) :
    let P := (canonicalSourceLawFrom S.transition S.transition_row_sum y).measure
    let X := S.trajectory
    let q := S.measure {ω | pathVisitCount y (X ω) = ⊤}
    let r := S.measure {ω | pathVisitCountAfterZero y (X ω) = ⊤}
    let a := ∫⁻ ω, atFiniteFirstHit y (pathInfiniteVisitsIndicator y) (X ω) ∂S.measure
    let b := (∫⁻ p, pathInfiniteVisitsIndicator y p ∂P) * S.measure (X ⁻¹' firstHitAtYEvent (actualFirstReturn y) y)
    q = r ∧ r = a ∧ a = b ∧ b = P (pathInfiniteVisitsSet y) * S.measure {ω | actualPositiveHitTime y (X ω) < ⊤} := by
  dsimp only
  have hset : {ω | pathVisitCount y (S.trajectory ω) = ⊤} =
      {ω | pathVisitCountAfterZero y (S.trajectory ω) = ⊤} := by
    ext ω
    exact pathVisitCount_infinite_iff_afterZero y (S.trajectory ω)
  refine ⟨congrArg S.measure hset, ?_, source_lintegral_atFiniteFirstHit S x y hν _ (pathInfiniteVisitsIndicator_measurable y), ?_⟩
  · have hI (p : ℕ → E) : atFiniteFirstHit y (pathInfiniteVisitsIndicator y) p = pathInfiniteVisitsIndicator y p := by
      have he := pathVisitCountAfterZero_eq_masked_shift _ y (actualFirstReturn_isFirstHitFamily y) p
      unfold atFiniteFirstHit pathInfiniteVisitsIndicator
      simp only [pathVisitCount_infinite_iff_afterZero y p, he]
      cases actualFirstReturn y p <;> simp
    simp_rw [hI]
    rw [← hset, ← lintegral_map (pathInfiniteVisitsIndicator_measurable y) S.measurable_trajectory,
      lintegral_pathInfiniteVisitsIndicator, Measure.map_apply S.measurable_trajectory (pathInfiniteVisitsSet_measurable y)]
    rfl
  · rw [lintegral_pathInfiniteVisitsIndicator, finitePositivePassage_endpoint_event]
    rfl

/-- The inclusive first hitting time gives the analogous factorization. On
the diagonal it is finite with probability one because the process starts
at the target. -/
theorem source_infiniteVisits_inclusive_factor (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0) :
    let P := (canonicalSourceLawFrom S.transition S.transition_row_sum y).measure
    let q := S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet y)
    let h := S.measure {ω | sourcePathFirstHit {y} (S.trajectory ω) < ⊤}
    q = P (pathInfiniteVisitsSet y) * h ∧ (x = y → h = 1) := by
  dsimp only
  let := S.probability
  have hν' : S.initialLaw = constructCmPointInitialLaw x := by
    rw [hν]
    funext a
    by_cases ha : a = x <;> simp [constructCmPointInitialLaw, ha]
  have hstart := sourceMarkovProcess_initial_point_ae S x hν'
  by_cases hxy : x = y
  · subst y
    have hmass : S.measure {ω | sourcePathFirstHit {x} (S.trajectory ω) < ⊤} = 1 := by
      rw [← measure_univ (μ := S.measure)]
      apply measure_congr
      filter_upwards [hstart] with ω hω
      have ht := (firstPassage_return_inside (S.trajectory ω) {x} hω).1
      simp [ht]
    rw [hmass, mul_one]
    exact ⟨sourceMarkov_infiniteVisits_probability S _ _ x hν rfl x, fun _ => rfl⟩
  · have he : {ω | sourcePathFirstHit {y} (S.trajectory ω) < ⊤} =ᵐ[S.measure]
        {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤} := by
      filter_upwards [hstart] with ω hω
      have hout : S.trajectory ω 0 ∉ ({y} : Set E) := by simpa [hω] using hxy
      have ht := firstPassage_eq_outside (S.trajectory ω) {y} hout
      rw [(setVisitCount_singleton (S.trajectory ω) y).1] at ht
      simp [ht]
    rw [measure_congr he]
    obtain ⟨h1,h2,h3,h4⟩ := source_infiniteVisits_firstHit_steps S x y hν
    exact ⟨h1.trans (h2.trans (h3.trans h4)), fun h => (hxy h).elim⟩

/-- The corresponding untruncated occupation identity in extended
nonnegative reals, keeping both expectations from the source display. -/
theorem source_greenVisits_firstHit_steps (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0) :
    let K := S.transition
    let P := (canonicalSourceLawFrom K S.transition_row_sum y).measure
    let a := ∫⁻ ω, atFiniteFirstHit y (pathVisitCount y) (S.trajectory ω) ∂S.measure
    let b := (∫⁻ p, pathVisitCount y p ∂P) * S.measure (S.trajectory ⁻¹' firstHitAtYEvent (actualFirstReturn y) y)
    kernelGreenPotentialStar K x y = a ∧ a = b ∧
      b = kernelGreenPotential K y y * S.measure {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤} := by
  dsimp only
  have hb : (∫⁻ p, pathVisitCount y p ∂(canonicalSourceLawFrom S.transition S.transition_row_sum y).measure) =
      kernelGreenPotential S.transition y y :=
    pathGreenPotential_eq_kernelGreenPotential S.transition _ (canonicalSourceLawFrom_marginal _ _) y y
  refine ⟨?_, source_lintegral_atFiniteFirstHit S x y hν _ (pathVisitCount_measurable y), ?_⟩
  · have hν' : S.initialLaw = constructCmPointInitialLaw x := by
      rw [hν]
      funext a
      by_cases ha : a = x <;> simp [constructCmPointInitialLaw, ha]
    have hh := (source_greenVisit_display S x y hν').1
    refine hh.trans (lintegral_congr fun ω => ?_)
    exact (setVisitCount_singleton (S.trajectory ω) y).2.2.1.trans
      (pathVisitCountAfterZero_eq_masked_shift _ y (actualFirstReturn_isFirstHitFamily y) (S.trajectory ω))
  · rw [hb, finitePositivePassage_endpoint_event]
    rfl

end ProSto.Markov
