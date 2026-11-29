import ProSto.Basics.StableLevyJ1ContinuousBoundary
import ProSto.Basics.StableLevyJ1FiniteHorizonPaths
import ProSto.Basics.StableLevyOriginalPolygonalWalk
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences

/-! Genuine Borel laws of the original continuous polygonal trajectories
in J1. Their full mass lies in the closed continuous-path subset. This
neither identifies all cylindrical/J1 Borel sets nor proves a stable
trajectory limit; the jump-limit interpolation needs its own M1 proof. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

instance stableLevyJ1Path_measurableSpace : MeasurableSpace StableLevyJ1Path := borel _
instance stableLevyJ1Path_borelSpace : BorelSpace StableLevyJ1Path := ⟨rfl⟩

def stableLevyJ1ContinuousEmbed (f : C(StableLevyJ1Time,ℝ)) : StableLevyJ1Path :=
  ⟨f,f.continuous.isCadlag⟩

theorem stableLevyJ1ContinuousEmbed_lipschitz : LipschitzWith 1 stableLevyJ1ContinuousEmbed := by
  apply LipschitzWith.of_edist_le
  intro f g
  apply (stableLevyJ1EDist_le_cost f g (OrderIso.refl _)).trans_eq
  simp [stableLevyJ1Cost,stableLevyJ1TimeError,stableLevyJ1SpaceError,ContinuousMap.edist_eq_iSup]

theorem stableLevyJ1_continuous_paths_closed : IsClosed {x : StableLevyJ1Path | Continuous x.val} := by
  apply isSeqClosed_iff_isClosed.mp
  intro x y hx hxy
  exact stableLevyJ1_limit_of_continuous x y hx hxy

def stableLevyOriginalPolygonalHorizonPath {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) : C(StableLevyJ1Time,ℝ) :=
  ⟨fun t => stableLevyOriginalPolygonalWalk X μ a n (stableLevyJ1ScaledTime T t) ω,
    (stableLevyOriginalPolygonalWalk_continuous X μ a n ω).comp (stableLevyJ1ScaledTime_continuous T)⟩

theorem stableLevyOriginalPolygonalHorizonPath_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) : Measurable (stableLevyOriginalPolygonalHorizonPath X μ a n T) :=
  ContinuousMap.measurable_iff_eval.mpr (fun t => stableLevyOriginalPolygonalWalk_measurable X hm μ a n (stableLevyJ1ScaledTime T t))

def stableLevyOriginalPolygonalJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) : StableLevyJ1Path :=
  stableLevyJ1ContinuousEmbed (stableLevyOriginalPolygonalHorizonPath X μ a n T ω)

theorem stableLevyOriginalPolygonalJ1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) : Measurable (stableLevyOriginalPolygonalJ1Trajectory X μ a n T) :=
  stableLevyJ1ContinuousEmbed_lipschitz.continuous.measurable.comp
    (stableLevyOriginalPolygonalHorizonPath_measurable X hm μ a n T)

def stableLevyOriginalPolygonalJ1Law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) :
    Measure StableLevyJ1Path := P.map (stableLevyOriginalPolygonalJ1Trajectory X μ a n T)

theorem stableLevyOriginalPolygonalJ1Law_continuous_paths {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) :
    stableLevyOriginalPolygonalJ1Law P X μ a n T {x | Continuous x.val} = 1 := by
  rw [stableLevyOriginalPolygonalJ1Law,Measure.map_apply
    (stableLevyOriginalPolygonalJ1Trajectory_measurable X hm μ a n T) stableLevyJ1_continuous_paths_closed.measurableSet]
  have he : (stableLevyOriginalPolygonalJ1Trajectory X μ a n T) ⁻¹' {x | Continuous x.val} = univ := by
    ext ω
    simp only [mem_preimage,mem_ofPred_eq,mem_univ,iff_true]
    exact (stableLevyOriginalPolygonalHorizonPath X μ a n T ω).continuous
  rw [he,measure_univ]

end ProSto.Basics
