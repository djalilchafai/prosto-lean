import ProSto.Basics.StableLevyCadlagDenseIncrementLaws

/-! Actual Euclidean joint laws of the dense increment vectors, derived
by measurable pushforward of the already proved raw vector laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_dense_euclidean_laws_eventually (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    ∀ᶠ n : ℕ in atTop, HasLaw
      (fun z : ℕ → ℝ => toLp 2 (fun j : Fin k =>
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u (stableLevyDenseRightApprox u hu (v j.succ) n)) z-
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u (stableLevyDenseRightApprox u hu (v j.castSucc) n)) z))
      ((stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1
        (fun j => u (stableLevyDenseRightApprox u hu (v j) n))).map (toLp 2))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  filter_upwards [stableLevyCadlagProcess_dense_increment_laws_eventually α p hα hα2 hp0 hp1 u hu0 hu v hv]
    with n hn
  have hφ : HasLaw (toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))
      ((stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1
        (fun j => u (stableLevyDenseRightApprox u hu (v j) n))).map (toLp 2))
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1
        (fun j => u (stableLevyDenseRightApprox u hu (v j) n))) :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.aemeasurable,rfl⟩
  exact hφ.fun_comp hn

end ProSto.Basics
