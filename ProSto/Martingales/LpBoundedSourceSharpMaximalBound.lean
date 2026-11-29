import ProSto.Martingales.LpBoundedSourceConvergence

/-!
# Sharp maximal bound by the terminal moment in `martborLp`

Source: `ch-martingales.tex:martborLp`, lines 1980–1993. The Doob/MCT
bound originally has the supremum of coordinate moments on its right.
Dominated convergence and moment monotonicity identify that supremum with
the terminal moment; substitution gives the sharp source constant.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Substituting the derived terminal moment into the source Doob bound. -/
theorem lpSource_sharp_maximal_bound_of_moment_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hAbs : Submartingale (fun n ω => |M n ω|) ℱ μ)
    (L : Ω → ℝ) (p : ℝ) (hp : 1 < p)
    (hS : MemLp (lpSourceMaximalReal M) (ENNReal.ofReal p) μ)
    (hInt : ∀ n, Integrable (fun ω => |M n ω| ^ p) μ)
    (hMono : Monotone (fun n => ∫ ω, |M n ω| ^ p ∂μ))
    (hMoment : Tendsto (fun n => ∫ ω, |M n ω| ^ p ∂μ) atTop
      (𝓝 (∫ ω, |L ω| ^ p ∂μ))) :
    (∫ ω, lpSourceMaximalReal M ω ^ p ∂μ) ≤
      (p / (p - 1)) ^ p * ∫ ω, |L ω| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hNonneg : ∀ ω, 0 ≤ lpSourceMaximalReal M ω := fun _ => ENNReal.toReal_nonneg
  have hSInt : Integrable (fun ω => lpSourceMaximalReal M ω ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hNonneg _)] using
      hS.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hLower (ω : Ω) : ENNReal.ofReal (lpSourceMaximalReal M ω ^ p) ≤
      ⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum (fun n ω => |M n ω|) n ω) ^ p) := by
    rw [lpSourceMaximalReal, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le]
    calc
      ENNReal.ofReal (doobMaximalProcessENN (fun n ω => |M n ω|) ω).toReal ^ p ≤
          doobMaximalProcessENN (fun n ω => |M n ω|) ω ^ p :=
        ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
      _ = ⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum (fun n ω => |M n ω|) n ω)) ^ p :=
        (ENNReal.orderIsoRpow p hp0).map_iSup _
      _ = _ := by
        apply iSup_congr
        intro n
        exact ENNReal.ofReal_rpow_of_nonneg (le_max_left 0 _) hp0.le
  have hDoob := doob_maximal_infinite_rpow_bound μ ℱ (fun n ω => |M n ω|) hAbs
    (fun n => Filter.Eventually.of_forall fun ω => abs_nonneg _) p hp hInt
  have hEach (n : ℕ) : (∫ ω, |M n ω| ^ p ∂μ) ≤ ∫ ω, |L ω| ^ p ∂μ := by
    exact ge_of_tendsto hMoment (Filter.eventually_atTop.mpr ⟨n, fun m hnm => hMono hnm⟩)
  have hENN : ENNReal.ofReal (∫ ω, lpSourceMaximalReal M ω ^ p ∂μ) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ENNReal.ofReal (∫ ω, |L ω| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hSInt
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hNonneg ω) p)]
    exact (lintegral_mono hLower).trans (hDoob.trans
      (mul_le_mul_of_nonneg_left (iSup_le fun n => ENNReal.ofReal_le_ofReal (hEach n)) (by positivity)))
  have hK : 0 ≤ (p / (p - 1)) ^ p := by positivity
  have hLint : 0 ≤ ∫ ω, |L ω| ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  rw [← ENNReal.ofReal_mul hK] at hENN
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hLint)).mp hENN

end ProSto.Martingales
