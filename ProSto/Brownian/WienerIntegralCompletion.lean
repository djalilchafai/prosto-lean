import ProSto.Brownian.WienerIntegralStepDensity

/-! Completion of the actual step-integrand map, in the source proof order.
Norm compatibility and dense range are preceding proved theorems, not inputs.
The resulting map is explicitly the L² limit of every step approximation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

def sourceWienerIntegral : SourceWienerHilbert →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (sourceWienerStepIntegralRaw P B hB).extendOfIsometry sourceWienerStepIntegrand_dense
    (sourceWienerStepIntegralRaw_norm P B hB)

theorem sourceWienerIntegral_step (a : SourceWienerStepCoefficients) :
    sourceWienerIntegral P B hB (sourceWienerStepIntegrand a) = sourceWienerStepIntegralRaw P B hB a :=
  LinearMap.extendOfIsometry_eq _ sourceWienerStepIntegrand_dense (sourceWienerStepIntegralRaw_norm P B hB) a

theorem sourceWienerIntegral_time (t : ℝ≥0) :
    sourceWienerIntegral P B hB (sourceWienerTimeVector t) = sourceWienerBrownianLp P B hB t := by
  have he := sourceWienerIntegral_step P B hB (Finsupp.single t 1)
  simpa [sourceWienerStepIntegrand,sourceWienerStepIntegralRaw] using he

theorem sourceWienerIntegral_interval {s t : ℝ≥0} (hst : s ≤ t) :
    sourceWienerIntegral P B hB (sourceWienerInterval s t) =
      sourceWienerBrownianLp P B hB t-sourceWienerBrownianLp P B hB s := by
  rw [sourceWienerInterval_eq_time_sub hst,map_sub,sourceWienerIntegral_time,sourceWienerIntegral_time]

theorem sourceWienerIntegral_interval_ae {s t : ℝ≥0} (hst : s ≤ t) :
    sourceWienerIntegral P B hB (sourceWienerInterval s t) =ᵐ[P] fun ω => B t ω-B s ω := by
  rw [sourceWienerIntegral_interval P B hB hst]
  exact sourceWienerBrownianLp_increment_ae P B hB s t

theorem sourceWienerIntegral_inner (f g : SourceWienerHilbert) :
    inner ℝ (sourceWienerIntegral P B hB f) (sourceWienerIntegral P B hB g) = inner ℝ f g :=
  (sourceWienerIntegral P B hB).inner_map_map f g

theorem sourceWienerStep_approximation_exists (f : SourceWienerHilbert) :
    ∃ a : ℕ → SourceWienerStepCoefficients,
      Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f) := by
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (sourceWienerStepIntegrand_dense f)
  choose a ha using hv
  refine ⟨a,?_⟩
  have he : (fun n => sourceWienerStepIntegrand (a n)) = v := funext ha
  rw [he]
  exact hlim

/-- L² completion and definition-independence for every actual source step
approximation, rather than a selected limiting-law interface. -/
theorem sourceWienerIntegral_tendsto_of_step_approximation (f : SourceWienerHilbert)
    (a : ℕ → SourceWienerStepCoefficients)
    (ha : Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f)) :
    Tendsto (fun n => sourceWienerStepIntegralRaw P B hB (a n)) atTop (𝓝 (sourceWienerIntegral P B hB f)) := by
  have he := (sourceWienerIntegral P B hB).continuous.continuousAt.tendsto.comp ha
  simpa only [Function.comp_def,sourceWienerIntegral_step] using he

theorem sourceWienerIntegral_unique (J : SourceWienerHilbert →L[ℝ] Lp ℝ 2 P)
    (hJ : ∀ t,J (sourceWienerTimeVector t) = sourceWienerBrownianLp P B hB t) :
    J = (sourceWienerIntegral P B hB).toContinuousLinearMap := by
  have hcomp : J.toLinearMap.comp sourceWienerStepIntegrand = sourceWienerStepIntegralRaw P B hB := by
    ext a
    simp [sourceWienerStepIntegrand,sourceWienerStepIntegralRaw,Finsupp.linearCombination_apply,Finsupp.sum,hJ]
  exact (LinearMap.extendOfNorm_unique sourceWienerStepIntegrand_dense 1
    (fun a => by rw [sourceWienerStepIntegralRaw_norm]; simp) J hcomp).symm

end ProSto.Brownian
