import ProSto.Poisson.PoissonArrivalSplitDensity
import ProSto.Poisson.PoissonUniformOrderKernelDensity
import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonResidualPath

/-! Source `stato` (iii): genuine regular conditional law from the original
iid exponential construction. The zero-probability conditioning notation
is represented by an actual measurable Markov kernel and disintegration. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_arrival_conditional_order_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    condDistrib (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1))
      (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) P
        =ᵐ[gammaMeasure ((n : ℝ)+1) rate] poissonUniformOrderKernel n := by
  let X := fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)
  let Y := fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)
  have hX : Measurable X := (measurable_sourcePoissonArrival _).comp (Measurable.of_eval hE)
  have hY : Measurable Y := Measurable.of_eval fun i =>
    (measurable_sourcePoissonArrival _).comp (Measurable.of_eval hE)
  have hl : P.map X = gammaMeasure ((n : ℝ)+1) rate :=
    (sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n).map_eq
  have hpos : ∀ᵐ t ∂P.map X, 0 < t := by
    apply (ae_map_iff hX.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr
    filter_upwards [sourcePoisson_wait_positive_ae P E rate hr hlaw] with ω hω
    have hs := sourcePoissonArrival_strictMono (fun k => E k ω) hω (show 0 < n+1 by omega)
    simpa [X, sourcePoissonArrival] using hs
  have hK : poissonUniformOrderDensityKernel n =ᵐ[P.map X] poissonUniformOrderKernel n :=
    hpos.mono fun t ht => poissonUniformOrderDensityKernel_eq_pos n t ht
  have hgf : Measurable (fun t => ENNReal.ofReal
      (if 0 < t then poissonArrivalGammaDensity rate n t else 0)) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.ite measurableSet_Ioi
    · unfold poissonArrivalGammaDensity
      fun_prop
    · exact measurable_const
  let : IsSFiniteKernel ((Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
      (poissonUniformOrderDensity n)) := poissonUniformOrderDensityKernel_sfinite n
  have hraw : (P.map X) ⊗ₘ poissonUniformOrderDensityKernel n =
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity
        (fun p => ENNReal.ofReal (if 0 < p.1 then poissonArrivalGammaDensity rate n p.1 else 0) *
          poissonUniformOrderDensity n p.1 p.2) := by
    rw [hl, poisson_arrival_gamma_strict_density, poissonUniformOrderDensityKernel,
      Measure.withDensity_compProd_withDensity (κ := Kernel.const ℝ (volume : Measure (Fin n → ℝ))) hgf (poissonUniformOrderDensity_joint_measurable n),
      Measure.compProd_const]
  have hjoint : P.map (fun ω => (X ω, Y ω)) = (P.map X) ⊗ₘ poissonUniformOrderKernel n := by
    rw [← Measure.compProd_congr hK, hraw]
    exact sourcePoisson_arrival_split_density P E hE rate hr hlaw hind n
  have h := condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable hjoint
  rwa [hl] at h

end ProSto.Poisson
