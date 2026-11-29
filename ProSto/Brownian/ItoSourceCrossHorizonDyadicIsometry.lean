import ProSto.Brownian.ItoSourceFiniteFamilyDifferenceIsometry
import ProSto.Brownian.ItoSourceFiniteEnergyIsometry

/-! Cross-horizon comparison of actual dyadic sums. Each is embedded into
its genuine finite interval family, and its two endpoint conventions are
proved AE equal. No shared grid, horizon or integral-compatibility premise
is introduced. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def intervalFamily (a : ItoSourceDyadicElement P F T) : ItoSourceIntervalFamily P F (Fin (2^a.level)) where
  start := fun i => itoSourceDyadicGrid T a.level i.val
  stop := fun i => itoSourceDyadicGrid T a.level (i.val+1)
  ordered := fun i => itoSourceDyadicGrid_monotone T a.level (Nat.le_succ i.val)
  coefficient := fun i => a.coefficient i.val
  measurable := fun i => a.measurable i.val
  memLp := fun i => a.memLp i.val

lemma intervalFamily_sum (a : ItoSourceDyadicElement P F T) (j : Fin d) (ω : Ω) :
    a.intervalFamily.sum (B := B) j ω=a.sum (B := B) j ω := by
  change (∑ i : Fin (2^a.level), a.coefficient i.val ω *
    (B (itoSourceDyadicGrid T a.level (i.val+1)) ω j-B (itoSourceDyadicGrid T a.level i.val) ω j))=_
  exact Fin.sum_univ_eq_sum_range (fun i => a.coefficient i ω *
    (B (itoSourceDyadicGrid T a.level (i+1)) ω j-B (itoSourceDyadicGrid T a.level i) ω j)) (2^a.level)

lemma intervalFamily_integrand (a : ItoSourceDyadicElement P F T) (p : ℝ × Ω) :
    a.intervalFamily.integrand p=itoSourceElementaryIntegrand (itoSourceDyadicGrid T a.level)
      a.coefficient (2^a.level) p.1 p.2 := by
  change (∑ i : Fin (2^a.level), if p.1∈Ioc (itoSourceDyadicGrid T a.level i.val : ℝ)
    (itoSourceDyadicGrid T a.level (i.val+1) : ℝ) then a.coefficient i.val p.2 else 0)=_
  exact Fin.sum_univ_eq_sum_range (fun i => if p.1∈Ioc (itoSourceDyadicGrid T a.level i : ℝ)
    (itoSourceDyadicGrid T a.level (i+1) : ℝ) then a.coefficient i p.2 else 0) (2^a.level)

lemma intervalFamily_integrand_ae (a : ItoSourceDyadicElement P F T) :
    a.intervalFamily.integrand =ᵐ[(volume : Measure ℝ).prod P] a.integrand := by
  filter_upwards [itoSourceElementaryCadlagIntegrand_ae P (itoSourceDyadicGrid T a.level)
    a.coefficient (2^a.level)] with p hp
  rw [a.intervalFamily_integrand p]
  exact hp.symm

/-- Primitive original-space sums across completely different horizons
retain the exact global time×probability L2 difference isometry. -/
theorem cross_horizon_L2_isometry (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F S) (b : ItoSourceDyadicElement P F T) :
    eLpNorm (fun ω => a.sum (B := B) j ω-b.sum (B := B) j ω) 2 P=
      eLpNorm (fun p : ℝ × Ω => a.integrand p-b.integrand p) 2 ((volume : Measure ℝ).prod P) := by
  calc
    _ = eLpNorm (fun ω => a.intervalFamily.sum (B := B) j ω-b.intervalFamily.sum (B := B) j ω) 2 P := by
      apply eLpNorm_congr_ae
      filter_upwards with ω
      rw [a.intervalFamily_sum j ω,b.intervalFamily_sum j ω]
    _ = eLpNorm (fun p : ℝ × Ω => a.intervalFamily.integrand p-b.intervalFamily.integrand p) 2
        ((volume : Measure ℝ).prod P) :=
      a.intervalFamily.difference_L2_isometry hB j b.intervalFamily
    _ = _ := by
      apply eLpNorm_congr_ae
      filter_upwards [a.intervalFamily_integrand_ae,b.intervalFamily_integrand_ae] with p ha hb
      rw [ha,hb]

end ItoSourceDyadicElement
end
end ProSto.Brownian
