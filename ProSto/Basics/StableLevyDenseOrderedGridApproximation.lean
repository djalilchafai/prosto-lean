import ProSto.Basics.StableLevyDenseRightApproxConvergence

/-! Actual dense right approximations of every ordered finite observation
grid are eventually ordered. Equal requested times use exactly the same
approximating coordinate, so no spurious nonzero zero-length block occurs. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_dense_grid_approx_eventually_monotone (u : ℕ → ℝ≥0) (hu : DenseRange u)
    {k : ℕ} (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    ∀ᶠ n : ℕ in atTop, Monotone (fun j : Fin (k+1) => u (stableLevyDenseRightApprox u hu (v j) n)) := by
  have hpair (j : Fin k) : ∀ᶠ n : ℕ in atTop,
      u (stableLevyDenseRightApprox u hu (v j.castSucc) n) ≤
        u (stableLevyDenseRightApprox u hu (v j.succ) n) := by
    by_cases he : v j.castSucc = v j.succ
    · exact Filter.Eventually.of_forall (fun n => by rw [he])
    · have hlt : v j.castSucc < v j.succ := lt_of_le_of_ne (hv (Fin.castSucc_le_succ j)) he
      exact ((stableLevyDenseRightApprox_time_tendsto u hu (v j.castSucc)).eventually_lt
        (stableLevyDenseRightApprox_time_tendsto u hu (v j.succ)) hlt).mono (fun n hn => hn.le)
  filter_upwards [Filter.eventually_all.mpr hpair] with n hn
  exact Fin.monotone_iff_le_succ.mpr hn

end ProSto.Basics
