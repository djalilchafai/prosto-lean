import ProSto.Brownian.ItoSourceFiniteEnergyIsometry

/-! The defined completed integral agrees with every actual finite dyadic
adapted stochastic sum. The elementary source integrand has its own derived
adaptation, càdlàg and finite-expected-energy interfaces. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

def integrandProcess (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a.integrand ((t : ℝ),ω)

lemma integrandProcess_adapted (a : ItoSourceDyadicElement P F T) : Adapted F a.integrandProcess :=
  itoSourceElementaryCadlagIntegrand_adapted F (itoSourceDyadicGrid T a.level)
    a.coefficient a.measurable (2^a.level)

lemma integrandProcess_cadlag (a : ItoSourceDyadicElement P F T) (ω : Ω) :
    IsCadlag (fun t => a.integrandProcess t ω) :=
  itoSourceElementaryCadlagIntegrand_cadlag (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient (2^a.level) ω

lemma integrandProcess_product_ae (a : ItoSourceDyadicElement P F T) :
    a.integrand =ᵐ[itoSourceTimeProbability P T]
      (fun p : ℝ × Ω => a.integrandProcess (Real.toNNReal p.1) p.2) := by
  have ht := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) (ν := P)).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with p hp
  change a.integrand p=a.integrand (((Real.toNNReal p.1 : ℝ≥0) : ℝ),p.2)
  rw [Real.coe_toNNReal p.1 hp.1.le]

lemma integrandProcess_finite_energy (a : ItoSourceDyadicElement P F T) :
    itoSourceExpectedEnergy P a.integrandProcess T < ∞ :=
  (itoSourceExpectedEnergy_iff_memLp P a.integrandProcess
    (fun t => (a.integrandProcess_adapted t).mono (F.le t) le_rfl)
    (Eventually.of_forall a.integrandProcess_cadlag) T).mpr
      (MemLp.ae_eq (hf_Lp := a.integrand_memLp) a.integrandProcess_product_ae)

/-- The completion recovers the actual original-space finite stochastic
sum; no elementary-agreement contract enters the integral definition. -/
theorem completed_integralLp {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) :
    sourceItoIntegralLp hB j a.integrandProcess a.integrandProcess_adapted
      (Eventually.of_forall a.integrandProcess_cadlag) T a.integrandProcess_finite_energy=
        a.integralLp hB j := by
  symm
  apply sourceItoIntegralLp_unique hB j a.integrandProcess a.integrandProcess_adapted
    (Eventually.of_forall a.integrandProcess_cadlag) T a.integrandProcess_finite_energy
      (fun _ => a) a.timeLp (a.integralLp hB j)
  · exact a.integrand_memLp.coeFn_toLp.trans a.integrandProcess_product_ae
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

end ItoSourceDyadicElement
end
end ProSto.Brownian
