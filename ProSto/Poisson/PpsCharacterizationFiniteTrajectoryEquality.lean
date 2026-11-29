import ProSto.Poisson.PpsCharacterizationFiniteValueLaw
import ProSto.Poisson.PpsCharacterizationCanonicalSource
import Mathlib.Data.Finset.Sort

/-! Source `pps-carac` (ii) ⇒ (i): sort an arbitrary finite observation
set, prepend zero, and reconstruct values from the independent increments.
The resulting law is the actual iid counting model's law. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_source_finite_trajectory_equality
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hII : PpsSourcePoissonIncrements P N rate) (I : Finset ℝ≥0) :
    P.map (fun ω (i : I) => N ω (i.val : ℝ)) =
      (sourcePoissonWaitLaw rate).map (fun w (i : I) => ppsCanonicalCount w (i.val : ℝ)) := by
  classical
  let : IsProbabilityMeasure (sourcePoissonWaitLaw rate) := sourcePoissonWaitLaw_isProbability rate hr
  let n := I.card
  let e : Fin n ≃o I := I.orderIsoOfFin rfl
  let time : Fin (n+1) → ℝ := Fin.cons 0 (fun i => ((e i).val : ℝ))
  have hnonneg (i : Fin (n+1)) : 0 ≤ time i := by
    cases i using Fin.cases with
    | zero => simp [time]
    | succ i => exact (e i).val.prop
  have hm : Monotone time := by
    intro i j hij
    cases i using Fin.cases with
    | zero => simpa only [time, Fin.cons_zero] using hnonneg j
    | succ i =>
      cases j using Fin.cases with
      | zero => change i.val+1 ≤ 0 at hij; omega
      | succ j =>
        have he : (e i).val ≤ (e j).val := e.monotone (Fin.succ_le_succ_iff.mp hij)
        change ((e i).val : ℝ) ≤ ((e j).val : ℝ)
        exact_mod_cast he
  have hstart : time 0 = 0 := by simp [time]
  have hactual := pps_source_ordered_value_law P N rate hII hzero hmono n time hnonneg hm hstart
  have hcanonical := pps_source_ordered_value_law (sourcePoissonWaitLaw rate) ppsCanonicalCount rate
    (ppsCanonicalCount_poisson_increments rate hr) (ppsCanonicalCount_initial_zero rate hr)
    (ppsCanonicalCount_monotone rate hr) n time hnonneg hm hstart
  have heq := hactual.map_eq.trans hcanonical.map_eq.symm
  let f : (Fin (n+1) → ℕ) → (I → ℕ) := fun v i => v ((e.symm i).succ)
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hma : Measurable (fun ω (i : Fin (n+1)) => N ω (time i)) := Measurable.of_eval fun i => hN _ (hnonneg i)
  have hmc : Measurable (fun w (i : Fin (n+1)) => ppsCanonicalCount w (time i)) :=
    Measurable.of_eval fun i => ppsCanonicalCount_measurable _
  have hmap := congrArg (fun μ : Measure (Fin (n+1) → ℕ) => μ.map f) heq
  rw [Measure.map_map hf hma, Measure.map_map hf hmc] at hmap
  simpa [f, time, Function.comp_def] using hmap

end ProSto.Poisson
