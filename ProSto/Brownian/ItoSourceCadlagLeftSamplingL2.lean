import ProSto.Brownian.ItoSourceCadlagLeftSampling
import ProSto.Martingales.LpBoundedSourceDominatedConvergence

/-! Actual L2 time approximation of compact càdlàg paths by measurable
left sampling. Boundedness is derived from càdlàg compactness and the
countable exceptional time set is derived in the preceding module. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace ProSto.Brownian
open ProSto.Basics
noncomputable section

theorem itoSource_cadlag_left_sampling_L2
    (μ : Measure StableLevyJ1Time) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f) (hmf : Measurable f)
    (a : ℕ → StableLevyJ1Time → StableLevyJ1Time)
    (hma : ∀ n, Measurable (a n)) (ha : ∀ n t, a n t ≤ t)
    (hlim : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 t)) :
    Tendsto (fun n => eLpNorm ((f ∘ a n) - f) 2 μ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_univ : IsCompact (univ : Set StableLevyJ1Time))).exists_pos_norm_le
  have hb (t : StableLevyJ1Time) : ‖f t‖ ≤ C := hbound _ ⟨t,mem_univ t,rfl⟩
  have hF : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hmf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
  have hS : MemLp (fun _ : StableLevyJ1Time => C) (ENNReal.ofReal 2) μ := memLp_const C
  have ht := ProSto.Martingales.lpSource_dominated_moments_and_Lp
    (fun n => f ∘ a n) (fun n => (hmf.comp (hma n)).aestronglyMeasurable)
    f (fun _ => C) 2 (by norm_num) hF hS (fun _ => hC.le)
    (Filter.Eventually.of_forall (fun t n => hb (a n t)))
    (itoSource_cadlag_left_sampling_time_ae μ f hf a ha hlim)
  simpa using ht.2

end
end ProSto.Brownian
