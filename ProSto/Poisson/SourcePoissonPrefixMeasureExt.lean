import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Map

/-! Finite-prefix uniqueness for the countable waiting-sequence law. This
measure-theoretic step passes from the source's finite residual blocks to
its entire residual sequence, without a future-law assumption. -/
open MeasureTheory
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_measure_eq_of_prefix
    (μ ν : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n, μ.map (fun w => fun j : Fin (n+1) => w j.val) =
      ν.map (fun w => fun j : Fin (n+1) => w j.val)) : μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℕ => μ.map I.restrict)
    (fun _ => rfl)
  intro I
  let n := I.sup id
  let f : (Fin (n+1) → ℝ) → (I → ℝ) :=
    fun v i => v ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.prop)⟩
  have hf : Measurable f := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hp : Measurable (fun w : ℕ → ℝ => fun j : Fin (n+1) => w j.val) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  calc
    ν.map I.restrict = (ν.map (fun w => fun j : Fin (n+1) => w j.val)).map f := by
      rw [Measure.map_map hf hp]
      rfl
    _ = (μ.map (fun w => fun j : Fin (n+1) => w j.val)).map f := by rw [h n]
    _ = μ.map I.restrict := by rw [Measure.map_map hf hp]; rfl

end ProSto.Poisson
