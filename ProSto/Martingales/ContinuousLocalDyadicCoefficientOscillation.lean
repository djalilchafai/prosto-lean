import ProSto.Martingales.ContinuousLocalPhysicalDyadicGrid

/-! Uniform continuity controls all actual finer-grid predecessor
coefficients on a fixed integer horizon, including zero horizon and repeated
or equal endpoint times. No oscillation estimate is an assumption. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_physicalDyadic_coefficients_vanish (f : ℝ≥0 → ℝ) (T : ℕ)
    (hc : ContinuousOn f (Icc (0 : ℝ≥0) (T : ℝ≥0))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j i : ℕ, i < T*(2 : ℕ)^(n+j) →
      |f (continuousLocal_physicalDyadicTime (n+j) i)-
        f (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^j))| ≤ ε := by
  have hu := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc)
  obtain ⟨δ,hδ,hu⟩ := hu ε hε
  have hmesh : Tendsto (fun n : ℕ => 1/(2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [hmesh.eventually (eventually_lt_nhds hδ)] with n hn
  intro j i hi
  let u := continuousLocal_physicalDyadicTime (n+j) i
  let v := continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^j)
  have hgap := continuousLocal_physicalDyadic_parent_gap n j i
  have hvu : v ≤ u := by exact_mod_cast (sub_nonneg.mp hgap.1)
  have huT : u ≤ (T : ℝ≥0) := by
    calc
      u ≤ continuousLocal_physicalDyadicTime (n+j) (T*(2 : ℕ)^(n+j)) :=
        continuousLocal_physicalDyadicTime_mono (n+j) (Nat.le_of_lt hi)
      _ = _ := continuousLocal_physicalDyadicTime_integer_horizon (n+j) T
  have hvT : v ≤ (T : ℝ≥0) := hvu.trans huT
  have hdist : dist u v < δ := by
    rw [NNReal.dist_eq,abs_of_nonneg hgap.1]
    exact hgap.2.trans hn
  have hout := hu u ⟨bot_le,huT⟩ v ⟨bot_le,hvT⟩ hdist
  simpa only [Real.dist_eq] using hout.le

end
end ProSto.Martingales
