import ProSto.Poisson.SourcePoissonResidualPrefixFactorization
import ProSto.Poisson.SourcePoissonPrefixMeasureExt
set_option linter.style.haveILetI false

/-! Source `pps-markov-faible`: pass from all derived finite residual blocks
to the actual infinite residual sequence, jointly with the entire past. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoissonWaitLaw_prefix (rate : ℝ) (hr : 0 < rate) (n : ℕ) :
    (sourcePoissonWaitLaw rate).map (fun w => fun j : Fin (n+1) => w j.val) =
      Measure.pi (fun _ : Fin (n+1) => expMeasure rate) := by
  haveI := isProbabilityMeasure_expMeasure hr
  calc
    _ = Measure.infinitePi (fun _ : Fin (n+1) => expMeasure rate) :=
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ => expMeasure rate)
        (f := fun j : Fin (n+1) => j.val) (by intro i j h; exact Fin.ext h)
    _ = _ := Measure.infinitePi_eq_pi _

/-- The full random residual sequence factors from each actual past event.
This identity includes past events of probability zero without normalization. -/
theorem sourcePoisson_restricted_residual_law
    (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0)
    (B : Set ({u : ℝ≥0 // u ≤ s} → ℕ)) (hB : MeasurableSet B) :
    ((sourcePoissonWaitLaw rate).restrict (sourcePoissonPast s ⁻¹' B)).map
        (sourcePoissonResidualAt s) =
      (sourcePoissonWaitLaw rate) (sourcePoissonPast s ⁻¹' B) • sourcePoissonWaitLaw rate := by
  haveI := sourcePoissonWaitLaw_isProbability rate hr
  have hA := hB.preimage (measurable_sourcePoissonPast s)
  haveI : IsFiniteMeasure ((sourcePoissonWaitLaw rate) (sourcePoissonPast s ⁻¹' B) •
      sourcePoissonWaitLaw rate) :=
    (sourcePoissonWaitLaw rate).smul_finite (measure_ne_top _ _)
  apply sourcePoisson_measure_eq_of_prefix
  intro n
  have hp : Measurable (fun w : ℕ → ℝ => fun j : Fin (n+1) => w j.val) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hres : Measurable (fun w => fun j : Fin (n+1) => sourcePoissonResidualAt s w j.val) :=
    hp.comp (measurable_sourcePoissonResidualAt s)
  ext D hD
  rw [Measure.map_map hp (measurable_sourcePoissonResidualAt s)]
  simp only [Function.comp_def]
  rw [Measure.map_apply hres hD, Measure.restrict_apply (hD.preimage hres)]
  rw [Measure.map_apply hp hD, Measure.smul_apply]
  have hf := sourcePoisson_residual_prefix_factorization rate hr s n B hB D hD
  have hc : (sourcePoissonWaitLaw rate)
      ((fun w : ℕ → ℝ => fun j : Fin (n+1) => w j.val) ⁻¹' D) =
      (Measure.pi (fun _ : Fin (n+1) => expMeasure rate)) D := by
    rw [← Measure.map_apply hp hD, sourcePoissonWaitLaw_prefix rate hr n]
  rw [hc]
  simpa only [Function.comp_def, Set.inter_def, Set.preimage, Set.mem_preimage, Set.mem_ofPred_eq,
    and_comm, smul_eq_mul] using hf

/-- The actual residual wait sequence has the original infinite iid law. -/
theorem sourcePoisson_residual_law (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) :
    HasLaw (sourcePoissonResidualAt s) (sourcePoissonWaitLaw rate) (sourcePoissonWaitLaw rate) := by
  haveI := sourcePoissonWaitLaw_isProbability rate hr
  refine ⟨(measurable_sourcePoissonResidualAt s).aemeasurable, ?_⟩
  simpa using sourcePoisson_restricted_residual_law rate hr s Set.univ MeasurableSet.univ

/-- The actual entire residual clock is independent of the actual entire past. -/
theorem sourcePoisson_residual_independent_past (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) :
    IndepFun (sourcePoissonResidualAt s) (sourcePoissonPast s) (sourcePoissonWaitLaw rate) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro D B hD hB
  have hm := sourcePoisson_restricted_residual_law rate hr s B hB
  have he := congrArg (fun μ : Measure (ℕ → ℝ) => μ D) hm
  rw [Measure.map_apply (measurable_sourcePoissonResidualAt s) hD,
    Measure.restrict_apply (hD.preimage (measurable_sourcePoissonResidualAt s)),
    Measure.smul_apply] at he
  have hl := (sourcePoisson_residual_law rate hr s).map_eq
  have hmass : (sourcePoissonWaitLaw rate) (sourcePoissonResidualAt s ⁻¹' D) =
      (sourcePoissonWaitLaw rate) D := by
    rw [← Measure.map_apply (measurable_sourcePoissonResidualAt s) hD, hl]
  rw [hmass]
  simpa only [smul_eq_mul, mul_comm] using he

end ProSto.Poisson
