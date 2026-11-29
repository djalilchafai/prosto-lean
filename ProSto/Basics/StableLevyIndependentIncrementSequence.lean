import ProSto.Basics.StableLevyFourierMartingaleBounds
import Mathlib.Probability.Independence.InfinitePi

/-! An actual countable sequence of independent stable increments for
arbitrary deterministic nonnegative durations, including zeros. This
supplies the inputs of the finite-grid Fourier martingale construction. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyIndependentIncrementSequenceLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ → ℝ≥0) :
    Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun n => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (d n))

instance stableLevyIndependentIncrementSequenceLaw_probability (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ → ℝ≥0) :
    IsProbabilityMeasure (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 d) := by
  unfold stableLevyIndependentIncrementSequenceLaw
  infer_instance

theorem stableLevyIndependentIncrementSequenceLaw_eval (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ → ℝ≥0) (n : ℕ) :
    HasLaw (fun z : ℕ → ℝ => z n) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (d n))
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 d) :=
  (measurePreserving_eval_infinitePi (fun j => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (d j)) n).hasLaw

theorem stableLevyIndependentIncrementSequenceLaw_independent (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ → ℝ≥0) :
    iIndepFun (fun n (z : ℕ → ℝ) => z n)
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 d) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)

theorem stableLevyIndependentIncrementSequenceLaw_fourier_martingale (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ → ℝ≥0) :
    Martingale
      (stableLevyIndependentProduct (fun n (z : ℕ → ℝ) => z n)
        (fun n => stableLevyFourierFactor α p θ (d n)))
      (ProSto.Martingales.simpleWalkIncrementFiltration (fun n (z : ℕ → ℝ) => z n)
        (fun n => measurable_pi_apply n))
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 d) :=
  stableLevy_fourier_factor_martingale _ _ (fun n => measurable_pi_apply n)
    (stableLevyIndependentIncrementSequenceLaw_independent α p hα hα2 hp0 hp1 d)
    α p θ hα hα2 hp0 hp1 d
    (stableLevyIndependentIncrementSequenceLaw_eval α p hα hα2 hp0 hp1 d)

end ProSto.Basics
