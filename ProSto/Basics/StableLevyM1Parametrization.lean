import ProSto.Basics.StableLevyM1FiniteGraphCurve

/-! Genuine M1 graph parametrizations are continuous, nondecreasing,
onto maps into the actual ordered completed graph. This definition does
not postulate their existence for arbitrary cadlag paths. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

structure StableLevyM1Parametrization (x : StableLevyJ1Path) where
  curve : StableLevyJ1Time → StableLevyM1CompletedGraph x
  continuous : Continuous (fun s => (curve s).val)
  monotone : Monotone curve
  surjective : Surjective curve

def stableLevyM1FiniteGraphCurve {ι : Type*} [Fintype ι] (u : ℕ → ℝ≥0)
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) (s : StableLevyJ1Time) :
    StableLevyM1CompletedGraph (stableLevyM1FinitePath c r z) :=
  stableLevyM1GraphFiberPoint _ (stableLevyM1GraphClock u s)
    (stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s)

theorem stableLevyM1FiniteGraphCurve_continuous {ι : Type*} [Fintype ι]
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) (hr0 : ∀ i,0 < r i)
    (hr : ∀ i,∃ j,u j = stableLevyM1UnitNNReal (r i)) :
    Continuous (fun s => (stableLevyM1FiniteGraphCurve u c r z s).val) := by
  have he : (fun s => (stableLevyM1FiniteGraphCurve u c r z s).val) =
      fun s => (stableLevyM1GraphClock u s,stableLevyM1FiniteGraphCurveValue u c r z s) := by
    funext s
    apply Prod.ext (show (stableLevyM1FiniteGraphCurve u c r z s).val.1 = stableLevyM1GraphClock u s from rfl)
    exact (stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 c r z hr0 hr s).symm
  rw [he]
  exact (stableLevyM1GraphClock_continuous u hu0 hu1).prodMk (stableLevyM1FiniteGraphCurveValue_continuous u c r z)

theorem stableLevyM1FiniteGraphCurve_mono {ι : Type*} [Fintype ι]
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) :
    Monotone (stableLevyM1FiniteGraphCurve u c r z) := by
  intro s t hst
  have hclock := stableLevyM1GraphClock_mono u hu0 hu1 hst
  rcases lt_or_eq_of_le hclock with hclock | hclock
  · exact (stableLevyM1Graph_le_iff _ _ _).mpr (Or.inl hclock)
  · change stableLevyM1GraphFiberPoint _ (stableLevyM1GraphClock u s) _ ≤ stableLevyM1GraphFiberPoint _ (stableLevyM1GraphClock u t) _
    rw [hclock]
    exact stableLevyM1GraphFiberPoint_mono _ _ (stableLevyM1GraphClockRamp_mono u _ hst)

end ProSto.Basics
