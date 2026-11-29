import ProSto.Martingales.ContinuousLocalQuadraticPartialCell
import ProSto.Martingales.ContinuousLocalPhysicalDyadicCell

/-! Monotonicity follows from actual clamped quadratic sums and continuity:
the single partial-cell error vanishes. No finite-variation or monotonicity
contract on the candidate limit is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_physicalQuadratic_limit_monotone
    (f A : ℝ≥0 → ℝ) (hc : Continuous f) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop)
    (hl : ∀ (T : ℕ) (t : ℝ≥0), t ≤ (T : ℝ≥0) →
      Tendsto (fun k => continuousLocal_simpleQuadraticSum (fun s (_ : Unit) => f s)
        (continuousLocal_physicalDyadicTime (u k)) (T*(2 : ℕ)^(u k)) t ()) atTop (𝓝 (A t))) :
    Monotone A := by
  intro s t hst
  obtain ⟨T,hT⟩ := exists_nat_gt (t : ℝ)
  have ht : t < (T : ℝ≥0) := by exact_mod_cast hT
  have hs : s < (T : ℝ≥0) := hst.trans_lt ht
  have herr : Tendsto (fun k => (f s-
      f (continuousLocal_physicalDyadicTime (u k) (continuousLocal_physicalDyadicCell (u k) s)))^2)
      atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => f s) atTop (𝓝 (f s))).sub
      (hc.continuousAt.tendsto.comp ((continuousLocal_physicalDyadicCell_left_tendsto s).comp hu))
    simpa only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0)] using hh.pow 2
  have hb (k : ℕ) := continuousLocal_quadratic_partial_cell_bound (fun s (_ : Unit) => f s)
    (continuousLocal_physicalDyadicTime (u k)) (continuousLocal_physicalDyadicTime_mono (u k))
    (T*(2 : ℕ)^(u k)) (continuousLocal_physicalDyadicCell (u k) s)
    (continuousLocal_physicalDyadicCell_before_horizon (u k) T s hs) s t hst
    (continuousLocal_physicalDyadicCell_bounds (u k) s).1
    (continuousLocal_physicalDyadicCell_bounds (u k) s).2.le ()
  have hh := le_of_tendsto_of_tendsto' (hl T s hs.le) ((hl T t ht.le).add herr) hb
  simpa only [add_zero] using hh

end
end ProSto.Martingales
