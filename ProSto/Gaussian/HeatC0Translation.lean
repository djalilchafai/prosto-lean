import ProSto.Gaussian.HeatSourceGeneratorFullTheorem
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! Actual translations on the real C₀ space, with its supremum norm. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

abbrev HeatC0Space (n : ℕ) := C₀(HeatGeneratorSpace n, ℝ)

def heatC0Translate {n : ℕ} (y : HeatGeneratorSpace n) (f : HeatC0Space n) : HeatC0Space n :=
  f.comp (Homeomorph.addRight y).toCocompactMap

@[simp] theorem heatC0Translate_apply {n : ℕ} (y : HeatGeneratorSpace n)
    (f : HeatC0Space n) (x : HeatGeneratorSpace n) : heatC0Translate y f x = f (x+y) := rfl

theorem heatC0_apply_norm_le {n : ℕ} (f : HeatC0Space n) (x : HeatGeneratorSpace n) :
    ‖f x‖ ≤ ‖f‖ := f.toBCF.norm_coe_le_norm x

theorem heatC0_norm_le {n : ℕ} {f : HeatC0Space n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr h

theorem heatC0Translate_norm_le {n : ℕ} (y : HeatGeneratorSpace n) (f : HeatC0Space n) :
    ‖heatC0Translate y f‖ ≤ ‖f‖ :=
  heatC0_norm_le (norm_nonneg _) (fun x => heatC0_apply_norm_le f (x+y))

def heatC0Eval {n : ℕ} (x : HeatGeneratorSpace n) : HeatC0Space n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by simpa using heatC0_apply_norm_le f x)

@[simp] theorem heatC0Eval_apply {n : ℕ} (x : HeatGeneratorSpace n) (f : HeatC0Space n) :
    heatC0Eval x f = f x := rfl

theorem heatC0Translate_continuous {n : ℕ} (f : HeatC0Space n) :
    Continuous (fun y : HeatGeneratorSpace n => heatC0Translate y f) := by
  apply Metric.continuous_iff.mpr
  intro y ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε/2) (by positivity)
  refine ⟨δ,hδ,fun z hz => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (heatC0_norm_le (by positivity : 0 ≤ ε/2) ?_) (by linarith)
  intro x
  change ‖f (x+z)-f (x+y)‖ ≤ ε/2
  rw [← dist_eq_norm]
  apply (hf ?_).le
  simpa only [dist_add_left] using hz

end ProSto.Gaussian
