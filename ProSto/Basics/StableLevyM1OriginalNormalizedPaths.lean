import ProSto.Basics.StableLevyM1OriginalCenteredInterpolation

/-! Exact identities between the original finite-horizon trajectories
and the actual normalized floor/polygon model. Physical value scaling is
explicit, with no reconstruction or coupling premise. -/
open MeasureTheory Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyM1OriginalHorizonSize (n : ℕ) (H : ℝ≥0) : ℝ := (n : ℝ)*(H : ℝ)

theorem stableLevyM1OriginalHorizonSize_pos (n : ℕ) (hn : 0 < n) (H : ℝ≥0) (hH : 0 < H) :
    0 < stableLevyM1OriginalHorizonSize n H := mul_pos (Nat.cast_pos.mpr hn) hH

theorem stableLevyM1NormalizedStep_scale (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) (c : ℝ) :
    stableLevyM1ValueScale c (stableLevyM1NormalizedStep w q hq) = stableLevyM1NormalizedStep (fun k => c*w k) q hq := by
  apply StableLevyJ1Path.ext
  funext t
  change c*(stableLevyM1NormalizedStep w q hq).val t = _
  rw [stableLevyM1NormalizedStep_apply,stableLevyM1NormalizedStep_apply,Finset.mul_sum]

theorem stableLevyM1NormalizedPolygon_scale (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) (c : ℝ) :
    stableLevyM1ValueScale c (stableLevyM1NormalizedPolygon w q hq) = stableLevyM1NormalizedPolygon (fun k => c*w k) q hq := by
  apply StableLevyJ1Path.ext
  funext t
  change c*ProSto.Brownian.donskerPolygonal w (stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal t) =
    ProSto.Brownian.donskerPolygonal (fun k => c*w k) (stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal t)
  have hh := stableLevyM1_donsker_affine_increments w c 0
    (stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal t)
  simpa only [mul_zero,add_zero] using hh.symm

theorem stableLevyM1_original_step_normalized {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ≥0) (hH : 0 < H) (ω : Ω) :
    stableLevyOriginalJ1Trajectory X μ a n H ω = stableLevyM1NormalizedStep
      (stableLevyM1OriginalCenteredIncrement X μ a n ω) (stableLevyM1OriginalHorizonSize n H)
      (stableLevyM1OriginalHorizonSize_pos n hn H hH) := by
  apply StableLevyJ1Path.ext
  funext t
  rw [stableLevyM1NormalizedStep_apply]
  change stableLevyOriginalWalk X μ a n (stableLevyJ1ScaledTime H t) ω = _
  rw [← stableLevyM1OriginalCenteredIncrement_sum X μ a n ω (stableLevyJ1ScaledTime H t)]
  have he : ProSto.Brownian.donskerFloorClock n (stableLevyJ1ScaledTime H t) =
      ⌊stableLevyM1OriginalHorizonSize n H*t.val⌋₊ := by
    unfold ProSto.Brownian.donskerFloorClock
    congr 1
    change (n : ℝ)*((H : ℝ)*t.val) = ((n : ℝ)*(H : ℝ))*t.val
    ring
  rw [he]

theorem stableLevyM1_original_polygon_normalized {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ≥0) (hH : 0 < H) (ω : Ω) :
    stableLevyLocalJ1Restriction (stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω) H =
      stableLevyM1NormalizedPolygon (stableLevyM1OriginalCenteredIncrement X μ a n ω)
        (stableLevyM1OriginalHorizonSize n H) (stableLevyM1OriginalHorizonSize_pos n hn H hH) := by
  apply StableLevyJ1Path.ext
  funext t
  change stableLevyOriginalPolygonalWalk X μ a n (stableLevyJ1ScaledTime H t) ω = _
  rw [← stableLevyM1OriginalCenteredIncrement_polygon X μ a n ω (stableLevyJ1ScaledTime H t)]
  have he : (n : ℝ≥0)*stableLevyJ1ScaledTime H t =
      stableLevyM1PositiveNNReal (stableLevyM1OriginalHorizonSize n H) (stableLevyM1OriginalHorizonSize_pos n hn H hH)*
        stableLevyM1UnitNNReal t := by
    apply NNReal.eq
    change (n : ℝ)*((H : ℝ)*t.val) = ((n : ℝ)*(H : ℝ))*t.val
    ring
  rw [he]
  rfl

theorem stableLevyM1_original_physical_step_normalized {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ≥0) (hH : 0 < H) (ω : Ω) :
    stableLevyLocalJ1PhysicalRestriction (stableLevyOriginalLocalJ1Trajectory X μ a n ω) H =
      stableLevyM1NormalizedStep (fun k => (H : ℝ)⁻¹*stableLevyM1OriginalCenteredIncrement X μ a n ω k)
        (stableLevyM1OriginalHorizonSize n H) (stableLevyM1OriginalHorizonSize_pos n hn H hH) := by
  change stableLevyM1ValueScale (H : ℝ)⁻¹ (stableLevyOriginalJ1Trajectory X μ a n H ω) = _
  rw [stableLevyM1_original_step_normalized X μ a n hn H hH ω,stableLevyM1NormalizedStep_scale]

theorem stableLevyM1_original_physical_polygon_normalized {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ≥0) (hH : 0 < H) (ω : Ω) :
    stableLevyLocalJ1PhysicalRestriction (stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω) H =
      stableLevyM1NormalizedPolygon (fun k => (H : ℝ)⁻¹*stableLevyM1OriginalCenteredIncrement X μ a n ω k)
        (stableLevyM1OriginalHorizonSize n H) (stableLevyM1OriginalHorizonSize_pos n hn H hH) := by
  change stableLevyM1ValueScale (H : ℝ)⁻¹
    (stableLevyLocalJ1Restriction (stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω) H) = _
  rw [stableLevyM1_original_polygon_normalized X μ a n hn H hH ω,stableLevyM1NormalizedPolygon_scale]

end ProSto.Basics
