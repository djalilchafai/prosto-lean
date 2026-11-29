import ProSto.Basics.StableLevyOriginalWalkMarginals
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A moving single increment with vanishing deterministic affine
coefficients vanishes in probability. Only equality of its original laws
and finiteness of the original measure are used, with no moment condition. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_moving_affine_increment_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (heq : ∀ k, IdentDistrib (X k) (X 0) P P)
    (j : ℕ → ℕ) (c d : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => c n*X (j n) ω+d n) atTop (fun _ => 0) := by
  have hfixed : TendstoInMeasure P (fun n ω => c n*X 0 ω+d n) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun n => (((hm 0).const_mul (c n)).add_const (d n)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro ω
    simpa only [MulZeroClass.zero_mul,zero_add] using (hc.mul_const (X 0 ω)).add hd
  intro ε hε
  have he (n : ℕ) :
      P {ω | ε ≤ edist (c n*X (j n) ω+d n) (0 : ℝ)} =
      P {ω | ε ≤ edist (c n*X 0 ω+d n) (0 : ℝ)} := by
    exact ((heq (j n)).comp (show Measurable (fun x : ℝ => c n*x+d n) by fun_prop)).measure_mem_eq
      ((isClosed_le continuous_const (by fun_prop : Continuous (fun x : ℝ => edist x 0))).measurableSet)
  exact (hfixed ε hε).congr' (Eventually.of_forall (fun n => (he n).symm))

end ProSto.Basics
