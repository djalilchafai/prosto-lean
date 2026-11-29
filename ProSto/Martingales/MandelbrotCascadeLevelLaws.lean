import ProSto.Martingales.MandelbrotCascadeLevelExpectations
import Mathlib.Probability.IdentDistribIndep

/-! Equal-law vertices at a fixed depth and the independent first level.
Source: exam2025:184–190. The unqualified parenthetical dependence wording
needs a separate boundary resolution; higher-depth joint laws are not proved here. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascadePrefix_ne_nil {k : ℕ} (a : mandelbrotCascadeLevel k) (j : Fin k) :
    mandelbrotCascadePrefix a j ≠ [] := by
  intro h
  have hh := mandelbrotCascadePrefix_length a j
  rw [h] at hh
  simp only [List.length_nil] at hh
  omega

theorem mandelbrotCascadeVertexEnergy_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hi : iIndepFun W P)
    (heq : ∀ v w, v ≠ [] → w ≠ [] → IdentDistrib (W v) (W w) P P)
    (root : ℝ) {k : ℕ} (a b : mandelbrotCascadeLevel k) :
    IdentDistrib (mandelbrotCascadeVertexEnergy W root a)
      (mandelbrotCascadeVertexEnergy W root b) P P := by
  have hvec : IdentDistrib (fun ω j => W (mandelbrotCascadePrefix a j) ω)
      (fun ω j => W (mandelbrotCascadePrefix b j) ω) P P :=
    IdentDistrib.pi
      (fun j => heq _ _ (mandelbrotCascadePrefix_ne_nil a j)
        (mandelbrotCascadePrefix_ne_nil b j))
      (hi.precomp (mandelbrotCascadePrefix_injective a))
      (hi.precomp (mandelbrotCascadePrefix_injective b))
  exact hvec.comp (show Measurable
    (fun u : Fin k → ℝ => root/(2:ℝ)^k * ∏ j, u j) by fun_prop)

theorem mandelbrotCascadeVertexEnergy_depth_one {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) (a : mandelbrotCascadeLevel 1) (ω : Ω) :
    mandelbrotCascadeVertexEnergy W root a ω = root/2 * W (List.ofFn a) ω := by
  simp [mandelbrotCascadeVertexEnergy,mandelbrotCascadePrefix]

theorem mandelbrotCascade_first_level_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ)
    (hi : iIndepFun W P) (root : ℝ) :
    iIndepFun (fun a : mandelbrotCascadeLevel 1 =>
      mandelbrotCascadeVertexEnergy W root a) P := by
  have hinj : Function.Injective (fun a : mandelbrotCascadeLevel 1 => List.ofFn a) := by
    intro a b h
    exact List.ofFn_injective h
  have h := (hi.precomp hinj).comp
    (fun _ (x : ℝ) => root/2*x) (fun _ => by fun_prop)
  apply h.congr
  intro a
  exact Filter.Eventually.of_forall (fun ω =>
    (mandelbrotCascadeVertexEnergy_depth_one W root a ω).symm)

end ProSto.Martingales
