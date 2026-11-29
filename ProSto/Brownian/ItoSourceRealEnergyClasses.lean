import ProSto.Brownian.ItoSourceTimeEnergyL1
import ProSto.Brownian.ItoSourceLocalEnergyContinuity
import ProSto.Brownian.ItoSourceElementaryCompensatorEnergy
import ProSto.Brownian.ItoSourceCompactEvaluation

/-! The actual adapted real energy clock and elementary compensators are
identified with the continuously constructed L1 time-energy classes. All
relations to ordinary pathwise integrals are derived from the source paths. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def sourceItoRealEnergy (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (sourceItoLocalEnergy H T ω).toReal

lemma sourceItoRealEnergy_adapted (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) : Adapted F (sourceItoRealEnergy H) :=
  fun t => ENNReal.measurable_toReal.comp (sourceItoLocalEnergy_adapted F H hH t)

lemma sourceItoRealEnergy_eq_integral (H : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : IsCadlag (fun t => H t ω)) (T : ℝ≥0) :
    sourceItoRealEnergy H T ω=∫ r in Ioc 0 (T : ℝ), (H (Real.toNNReal r) ω)^2 := by
  rw [sourceItoRealEnergy,sourceItoLocalEnergy_eq_pathwiseEnergy H ω hc T]
  unfold itoSourcePathwiseEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal (itoSource_cadlag_square_integrableOn (fun t => H t ω) hc T)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))

lemma sourceItoTimeEnergyLp_ae_realEnergy
    (P : Measure Ω) [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {S T : ℝ≥0} (hST : S ≤ T)
    (L : Lp ℝ 2 (itoSourceTimeProbability P T))
    (hL : (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => H (Real.toNNReal p.1) p.2)) :
    (sourceItoTimeEnergyLp P hST L : Ω → ℝ) =ᵐ[P] sourceItoRealEnergy H S := by
  have he := sourceItoTimeEnergyLp_ae P hST L (fun p => H (Real.toNNReal p.1) p.2) hL
  filter_upwards [he,hc] with ω heω hcω
  exact heω.trans (sourceItoRealEnergy_eq_integral H ω hcω S).symm

namespace ItoSourceDyadicElement
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

def compensator (a : ItoSourceDyadicElement P F T) : ℝ≥0 → Ω → ℝ :=
  sourceItoElementaryCompensator (itoSourceDyadicGrid T a.level) a.coefficient (2^a.level)

lemma compensator_clamp (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) :
    a.compensator t=a.compensator (min t T) := by
  funext ω
  unfold compensator sourceItoElementaryCompensator
  apply Finset.sum_congr rfl
  intro i hi
  have hright : itoSourceDyadicGrid T a.level (i+1) ≤ T := by
    calc
      _ ≤ itoSourceDyadicGrid T a.level (2^a.level) :=
        itoSourceDyadicGrid_monotone T a.level (Finset.mem_range.mp hi)
      _ = T := itoSourceDyadicGrid_terminal T a.level
  have hleft := (itoSourceDyadicGrid_monotone T a.level (Nat.le_succ i)).trans hright
  simp only [min_assoc,min_eq_right hright,min_eq_right hleft]

lemma timeEnergyLp_ae_compensator (a : ItoSourceDyadicElement P F T) {S : ℝ≥0} (hST : S ≤ T) :
    (sourceItoTimeEnergyLp P hST a.timeLp : Ω → ℝ) =ᵐ[P] a.compensator S := by
  have he := sourceItoTimeEnergyLp_ae P hST a.timeLp a.integrand a.integrand_memLp.coeFn_toLp
  filter_upwards [he] with ω hω
  exact hω.trans (sourceItoElementaryCompensator_eq_integral (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient (2^a.level) S ω).symm

variable {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def compensatedSquare (j : Fin d) (a : ItoSourceDyadicElement P F T) : ℝ≥0 → Ω → ℝ :=
  sourceItoElementaryCompensatedSquare (fun t ω => B t ω j)
    (itoSourceDyadicGrid T a.level) a.coefficient (2^a.level)

lemma compensatedSquare_martingale (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : Martingale (a.compensatedSquare (B := B) j) F P :=
  sourceItoElementaryCompensatedSquare_martingale hB j (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient a.measurable a.memLp (2^a.level)

lemma compensatedSquare_L1_class (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) :
    (a.compensatedSquare_martingale hB j |>.integrable t).toL1 (a.compensatedSquare (B := B) j t) =
      sourceItoSquareLp P (a.processLp hB j t)-sourceItoTimeEnergyLp P (min_le_right t T) a.timeLp := by
  apply Lp.ext
  have hQ := (a.compensatedSquare_martingale hB j |>.integrable t).coeFn_toL1
  have hS := sourceItoSquareLp_ae P (a.processLp hB j t)
  have hA := a.timeEnergyLp_ae_compensator (min_le_right t T)
  have hSub := Lp.coeFn_sub (sourceItoSquareLp P (a.processLp hB j t))
    (sourceItoTimeEnergyLp P (min_le_right t T) a.timeLp)
  filter_upwards [hQ,hS,hA,hSub,a.processLp_ae hB j t] with ω hq hs ha hsub hp
  rw [hq,hsub]
  simp only [Pi.sub_apply]
  rw [hs,ha,hp]
  change (a.process (B := B) j t ω)^2-a.compensator t ω =
    (a.process (B := B) j t ω)^2-a.compensator (min t T) ω
  rw [a.compensator_clamp t]

end ItoSourceDyadicElement
end
end ProSto.Brownian
