import ProSto.Brownian.ItoSourceFiniteEnergyIsometry
import ProSto.Brownian.WienerIntegralTimeHilbert

/-! The actual finite-horizon deterministic source integrand in the
accepted Wiener Hilbert space. Càdlàg compactness derives its finite energy;
no deterministic L2 or product-law contract is an extra premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSourceWienerTime_restrict (T : ℝ≥0) :
    sourceWienerTimeMeasure.restrict (Ioc (0 : ℝ) T)=(volume : Measure ℝ).restrict (Ioc 0 (T : ℝ)) := by
  rw [sourceWienerTimeMeasure,Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  apply Set.inter_eq_left.mpr
  intro r hr
  exact hr.1.le

lemma itoSourceDeterministic_time_memLp (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) :
    MemLp (fun r : ℝ => h (Real.toNNReal r)) 2 ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) :=
  (memLp_two_iff_integrable_sq ((itoSource_cadlag_measurable h hc).comp
    measurable_real_toNNReal).aestronglyMeasurable).mpr
      (itoSource_cadlag_square_integrableOn h hc T)

def sourceItoDeterministicTimeFunction (h : ℝ≥0 → ℝ) (T : ℝ≥0) (r : ℝ) : ℝ :=
  (Ioc (0 : ℝ) T).indicator (fun r => h (Real.toNNReal r)) r

lemma sourceItoDeterministicTimeFunction_memLp (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) :
    MemLp (sourceItoDeterministicTimeFunction h T) 2 sourceWienerTimeMeasure := by
  change MemLp ((Ioc (0 : ℝ) T).indicator (fun r => h (Real.toNNReal r))) 2 sourceWienerTimeMeasure
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,itoSourceWienerTime_restrict]
  exact itoSourceDeterministic_time_memLp h hc T

def sourceItoDeterministicTimeVector (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) : SourceWienerHilbert :=
  (sourceItoDeterministicTimeFunction_memLp h hc T).toLp (sourceItoDeterministicTimeFunction h T)

lemma sourceItoDeterministicTimeVector_ae (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) :
    (sourceItoDeterministicTimeVector h hc T : ℝ → ℝ) =ᵐ[sourceWienerTimeMeasure]
      sourceItoDeterministicTimeFunction h T :=
  (sourceItoDeterministicTimeFunction_memLp h hc T).coeFn_toLp

lemma sourceItoDeterministicTimeVector_edist (h k : ℝ≥0 → ℝ) (hc : IsCadlag h) (kc : IsCadlag k)
    (T : ℝ≥0) :
    edist (sourceItoDeterministicTimeVector h hc T) (sourceItoDeterministicTimeVector k kc T)=
      eLpNorm (fun r : ℝ => h (Real.toNNReal r)-k (Real.toNNReal r)) 2
        ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) := by
  rw [sourceItoDeterministicTimeVector,sourceItoDeterministicTimeVector,Lp.edist_toLp_toLp]
  have he : sourceItoDeterministicTimeFunction h T-sourceItoDeterministicTimeFunction k T=
      (Ioc (0 : ℝ) T).indicator (fun r => h (Real.toNNReal r)-k (Real.toNNReal r)) := by
    funext r
    by_cases hr : r∈Ioc (0 : ℝ) T <;> simp [sourceItoDeterministicTimeFunction,hr]
  rw [he,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,itoSourceWienerTime_restrict]

def sourceItoDeterministicProcess {Ω : Type*} (h : ℝ≥0 → ℝ) (t : ℝ≥0) (_ : Ω) : ℝ := h t

lemma sourceItoDeterministicProcess_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (h : ℝ≥0 → ℝ) : Adapted F (sourceItoDeterministicProcess h) :=
  fun _ => measurable_const

lemma sourceItoDeterministicProcess_cadlag {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : ℝ≥0 → ℝ) (hc : IsCadlag h) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => sourceItoDeterministicProcess h t ω) := Eventually.of_forall (fun _ => hc)

lemma sourceItoDeterministicProcess_finite_energy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) :
    itoSourceExpectedEnergy P (sourceItoDeterministicProcess h) T < ∞ := by
  apply (itoSourceExpectedEnergy_iff_memLp P (sourceItoDeterministicProcess h)
    (fun _ => measurable_const) (sourceItoDeterministicProcess_cadlag P h hc) T).mpr
  have hh := (itoSourceDeterministic_time_memLp h hc T).comp_measurePreserving
    (measurePreserving_fst (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) (ν := P))
  convert hh using 1 <;> rfl

end
end ProSto.Brownian
