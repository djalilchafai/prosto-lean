import ProSto.Basics.StableLevyCountableFiniteLaws
import ProSto.Basics.StableLevyOrderedDifferenceLaws
import Mathlib.Order.Fin.Tuple

/-! Actual joint increment laws on any ordered countable-time schedule,
without requiring the first requested time to be zero. The origin is
prepended and then its extra increment is removed by injective restriction. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

set_option maxHeartbeats 800000 in
theorem stableLevyCountableProcessLaw_arbitrary_increment_independent (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) {k : ℕ} (s : Fin (k+1) → ℕ)
    (hs : Monotone (u ∘ s)) :
    iIndepFun (fun j : Fin k => fun z : ℕ → ℝ => z (s j.succ)-z (s j.castSucc))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let ext : Fin (k+2) → ℕ := Fin.cons 0 s
  have hmono : Monotone (u ∘ ext) := by
    change Monotone (u ∘ Fin.cons 0 s)
    rw [Fin.comp_cons,hu0]
    exact hs.vecCons bot_le
  have hzero : u (ext 0) = 0 := by simpa only [ext,Fin.cons_zero] using hu0
  have hi := stableLevyCountableProcessLaw_increment_independent α p hα hα2 hp0 hp1 u ext hmono hzero
  have hr := hi.precomp (g := (Fin.succ : Fin k → Fin (k+1))) (Fin.succ_injective k)
  simpa only [ext,Fin.castSucc_succ,Fin.cons_succ] using hr

set_option maxHeartbeats 800000 in
theorem stableLevyCountableProcessLaw_arbitrary_increment_vector (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) {k : ℕ} (s : Fin (k+1) → ℕ)
    (hs : Monotone (u ∘ s)) :
    HasLaw (fun z : ℕ → ℝ => fun j : Fin k => z (s j.succ)-z (s j.castSucc))
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 (u ∘ s))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  have hi := stableLevyCountableProcessLaw_arbitrary_increment_independent α p hα hα2 hp0 hp1 u hu0 s hs
  exact hi.hasLaw_pi (fun j => stableLevyCountableProcessLaw_sub α p hα hα2 hp0 hp1 u
    (s j.castSucc) (s j.succ) (hs (Fin.castSucc_le_succ j)))

end ProSto.Basics
