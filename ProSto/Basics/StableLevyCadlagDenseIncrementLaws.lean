import ProSto.Basics.StableLevyCadlagProcessCountableVersion
import ProSto.Basics.StableLevyCountableArbitraryIncrementLaws
import ProSto.Basics.StableLevyDenseOrderedGridApproximation

/-! Actual joint laws of dense approximating increment vectors of the
constructed càdlàg process. They are derived from the simultaneous
countable version and eventual order of the actual approximating times. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

set_option maxHeartbeats 800000 in
theorem stableLevyCadlagProcess_dense_increment_laws_eventually (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    ∀ᶠ n : ℕ in atTop, HasLaw
      (fun z : ℕ → ℝ => fun j : Fin k =>
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u (stableLevyDenseRightApprox u hu (v j.succ) n)) z-
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u (stableLevyDenseRightApprox u hu (v j.castSucc) n)) z)
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1
        (fun j => u (stableLevyDenseRightApprox u hu (v j) n)))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  filter_upwards [stableLevy_dense_grid_approx_eventually_monotone u hu v hv] with n hn
  have hr := stableLevyCountableProcessLaw_arbitrary_increment_vector α p hα hα2 hp0 hp1 u hu0
    (fun j => stableLevyDenseRightApprox u hu (v j) n) hn
  apply hr.congr
  filter_upwards [stableLevyCadlagProcess_countable_simultaneous_ae α p hα hα2 hp0 hp1 u hu0 hu] with z hz
  funext j
  rw [hz,hz]

end ProSto.Basics
