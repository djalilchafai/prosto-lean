import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Finite cumulative-sum reconstruction of the vector of positions from its
ordered increments. This is the algebraic step from the source Brownian
increment definition to whole deterministic future-path laws. -/
open MeasureTheory
noncomputable section
namespace ProSto.Brownian

variable {V : Type*} [NormedAddCommGroup V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V]

theorem brownian_partialSum_continuous (n : ℕ) :
    Continuous (Fin.partialSum : (Fin n → V) → Fin (n+1) → V) := by
  apply continuous_pi
  intro i
  induction i using Fin.inductionOn with
  | zero => simpa only [Fin.partialSum_zero] using (continuous_const : Continuous (fun _ : Fin n → V => (0 : V)))
  | succ i ih =>
    simp only [Fin.partialSum_succ]
    exact ih.add (continuous_apply i)

theorem brownian_partialSum_increments {n : ℕ} (v : Fin (n+1) → V) :
    Fin.partialSum (fun i : Fin n => v i.succ - v i.castSucc) =
      fun i => v i - v 0 := by
  funext i
  induction i using Fin.inductionOn with
  | zero => simp
  | succ i ih =>
    rw [Fin.partialSum_succ, ih]
    abel

end ProSto.Brownian
