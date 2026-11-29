import ProSto.Basics.StableLevySeriesProcessModel
import ProSto.Basics.StableLevyOrderedFiniteLaws
import ProSto.Basics.StableLevyRealVectorFourierIntegral
import ProSto.Basics.StableLevyIndependentGroups

/-! Actual joint stable increment laws and mutual independence for the
constructed series process, derived from its joint Fourier identity. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevySeriesProcess_increment_vector_law (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    HasLaw (fun ω : StableLevySeriesProcessSample => fun j : Fin k =>
      stableLevySeriesProcess α p (v j.succ) ω-stableLevySeriesProcess α p (v j.castSucc) ω)
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v) (stableLevySeriesProcessInput α p) := by
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  let P := stableLevySeriesProcessInput α p
  let Y : Fin k → StableLevySeriesProcessSample → ℝ := fun j ω =>
    stableLevySeriesProcess α p (v j.succ) ω-stableLevySeriesProcess α p (v j.castSucc) ω
  have hm (j : Fin k) : Measurable (Y j) :=
    (stableLevySeriesProcess_measurable α p hα2 _).sub (stableLevySeriesProcess_measurable α p hα2 _)
  have hvec : Measurable (fun ω => fun j => Y j ω) := measurable_pi_iff.mpr hm
  refine ⟨hvec.aemeasurable,?_⟩
  change P.map (fun ω => fun j => Y j ω) = Measure.pi (fun j => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (v j.succ-v j.castSucc))
  apply charFun_eq_pi_iff.mp
  intro θ
  rw [Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable hvec]
  change charFun (P.map (fun ω => toLp 2 (fun j => Y j ω))) θ = _
  rw [stableLevy_real_vector_fourier_integral P Y hm θ]
  change (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevySeriesProcess α p (v j.succ) ω-
    stableLevySeriesProcess α p (v j.castSucc) ω)*(θ j) : ℝ) : ℂ)*Complex.I) ∂P) = _
  rw [stableLevySeriesProcess_joint_fourier α p hα hα2 hp0 hp1 v hv (fun j => θ j)]
  simp_rw [stableLevyProcessMarginal_characteristic]
  apply Finset.prod_congr rfl
  intro j hj
  rw [NNReal.coe_sub (hv (Fin.castSucc_le_succ j))]

theorem stableLevySeriesProcess_increments_independent (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    iIndepFun (fun j : Fin k => fun ω : StableLevySeriesProcessSample =>
      stableLevySeriesProcess α p (v j.succ) ω-stableLevySeriesProcess α p (v j.castSucc) ω) (stableLevySeriesProcessInput α p) := by
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  let P := stableLevySeriesProcessInput α p
  let Q := stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v
  let Z := fun ω : StableLevySeriesProcessSample => fun j : Fin k =>
    stableLevySeriesProcess α p (v j.succ) ω-stableLevySeriesProcess α p (v j.castSucc) ω
  have hm : Measurable Z := measurable_pi_iff.mpr (fun j =>
    (stableLevySeriesProcess_measurable α p hα2 _).sub (stableLevySeriesProcess_measurable α p hα2 _))
  have hLaw : HasLaw Z Q P := stableLevySeriesProcess_increment_vector_law α p hα hα2 hp0 hp1 v hv
  have hIQ : iIndepFun (fun j : Fin k => fun x : Fin k → ℝ => x j) Q :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  exact stableLevy_independence_pullback P Q Z (hLaw.measurePreserving hm)
    (fun j (x : Fin k → ℝ) => x j) (fun j => measurable_pi_apply j) hIQ

end ProSto.Basics
