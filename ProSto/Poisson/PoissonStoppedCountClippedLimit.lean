import ProSto.Poisson.PoissonStoppedShiftDyadicLimit

/-! The printed bounded upper approximation of T∧s used to establish
measurability of N_T in the stopping sigma-algebra. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

def poissonStoppedCountApprox {Ω : Type*} (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞)
    (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℕ :=
  if T ω ≤ (s : ℝ≥0∞) then sourcePoissonIidPath E ω
    (min (poissonStoppingDyadic T n ω) (s : ℝ≥0∞)).toNNReal else 0

theorem poissonStoppedCountApprox_tendsto {Ω : Type*} (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞)
    (s : ℝ≥0) (ω : Ω) : Tendsto (fun n => poissonStoppedCountApprox E T s n ω) atTop
      (𝓝 (if T ω ≤ (s : ℝ≥0∞) then sourcePoissonStoppedCount E T ω else 0)) := by
  classical
  by_cases hω : T ω ≤ (s : ℝ≥0∞)
  · have hf : T ω < ∞ := hω.trans_lt ENNReal.coe_lt_top
    have hn (n : ℕ) : poissonStoppingDyadic T n ω < ∞ :=
      (poissonStoppingDyadic_finite_iff T n ω).mpr hf
    have hs : (T ω).toNNReal ≤ s := by
      simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hω
    have he (n : ℕ) : (min (poissonStoppingDyadic T n ω) (s : ℝ≥0∞)).toNNReal =
        min (poissonStoppingDyadic T n ω).toNNReal s := by
      rw [← ENNReal.coe_toNNReal (hn n).ne, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
      simp only [ENNReal.toNNReal_coe]
    have hlim : Tendsto (fun n => (min (poissonStoppingDyadic T n ω) (s : ℝ≥0∞)).toNNReal)
        atTop (𝓝 (T ω).toNNReal) := by
      simp_rw [he]
      simpa only [min_eq_left hs] using (poissonStoppingDyadic_tendsto_finite T ω hf).min
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s))
    have hge (n : ℕ) : (T ω).toNNReal ≤
        (min (poissonStoppingDyadic T n ω) (s : ℝ≥0∞)).toNNReal := by
      rw [he]
      exact le_min (ENNReal.toNNReal_mono (hn n).ne (poissonStoppingDyadic_le T n ω)) hs
    have hwithin : Tendsto (fun n => (min (poissonStoppingDyadic T n ω) (s : ℝ≥0∞)).toNNReal)
        atTop (𝓝[Ici (T ω).toNNReal] (T ω).toNNReal) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hge⟩
    have hN := (sourcePoissonPath_rightContinuous_all (fun k => E k ω) (T ω).toNNReal).tendsto.comp hwithin
    simpa only [poissonStoppedCountApprox, ite_eq_left hω, sourcePoissonStoppedCount, ite_eq_right hf.ne, Function.comp_def, sourcePoissonIidPath] using hN
  · simp only [poissonStoppedCountApprox, ite_eq_right hω]
    exact tendsto_const_nhds

end ProSto.Poisson
