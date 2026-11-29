import ProSto.Basics.StableLevyCadlagEuclideanIncrementLaws

/-! Genuine raw joint increment laws and mutual independence of the
constructed càdlàg process at every ordered finite real-time schedule. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_increment_vector_law (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    HasLaw (fun z : ℕ → ℝ => fun j : Fin k =>
      stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.succ) z-
      stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.castSucc) z)
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v)
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let Q := stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v
  have hφ : HasLaw (fun z : EuclideanSpace ℝ (Fin k) => z.ofLp) Q (Q.map (toLp 2)) := by
    refine ⟨(PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.aemeasurable,?_⟩
    rw [Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
      (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable]
    have he : (fun z : EuclideanSpace ℝ (Fin k) => z.ofLp) ∘ (toLp 2) = id := by
      funext z
      rfl
    rw [he,Measure.map_id]
  exact hφ.fun_comp (stableLevyCadlagProcess_euclidean_increment_law α p hα hα2 hp0 hp1 u hu0 hu v hv)

set_option maxHeartbeats 800000 in
theorem stableLevyCadlagProcess_increment_independent (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    iIndepFun (fun j : Fin k => fun z : ℕ → ℝ =>
      stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.succ) z-
      stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.castSucc) z)
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let Q := stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v
  let Y := stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0
  let Z := fun z : ℕ → ℝ => fun j : Fin k => Y (v j.succ) z-Y (v j.castSucc) z
  have hm : Measurable Z := measurable_pi_iff.mpr (fun j =>
    (stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu _).sub
      (stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu _))
  have hLaw : HasLaw Z Q P := stableLevyCadlagProcess_increment_vector_law α p hα hα2 hp0 hp1 u hu0 hu v hv
  have hIQ : iIndepFun (fun j : Fin k => fun z : Fin k → ℝ => z j) Q := by
    change iIndepFun (fun j : Fin k => fun z : Fin k → ℝ => z j)
      (Measure.pi (fun j => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (v j.succ-v j.castSucc)))
    exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  exact stableLevy_independence_pullback P Q Z (hLaw.measurePreserving hm)
    (fun j (z : Fin k → ℝ) => z j) (fun j => measurable_pi_apply j) hIQ

end ProSto.Basics
