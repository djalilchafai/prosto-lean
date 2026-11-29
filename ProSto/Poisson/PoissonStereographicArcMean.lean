import ProSto.Poisson.PoissonStereographicActualArcCounts
import ProSto.Poisson.PoissonCountMarginalFromArrivals
import ProSto.Poisson.PpsPoissonUnitMoments

/-! Actual expected numbers of stereographic Poisson tops in arcs, derived
from the original iid exponential waits and their actual counting path. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonStereographic_count_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hl : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)) P ∧
      (∫ ω, (sourcePoissonCount (fun i => E i ω) t : ℝ) ∂P) = rate*t := by
  let r : ℝ≥0 := ⟨rate*t,mul_nonneg hr.le ht⟩
  have hN := sourcePoisson_count_has_poisson_law P E hE rate hr hl hi t ht
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw r) (poissonMeasure r) :=
    ⟨by fun_prop,rfl⟩
  have hh := hcast.comp hN
  exact ⟨hh.integrable (integrable_id_realPoissonUnitLaw r),
    hh.integral_eq.trans (integral_id_realPoissonUnitLaw r)⟩

theorem poissonStereographic_arc_count_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (rate : ℝ) (hr : 0 < rate)
    (hl : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (fun ω => (poissonStereographicArcCount (fun i => E i ω) s t : ℝ)) =ᵐ[P]
      (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ) -
        (sourcePoissonCount (fun i => E i ω) s : ℝ)) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hl hi] with ω hw
  rw [poissonStereographicArcCount_eq _ hw.1 hw.2 s t hs hst,
    Nat.cast_sub (sourcePoissonCount_mono _ s t hs hst hw.1 hw.2)]

theorem poissonStereographic_arc_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hl : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => (poissonStereographicArcCount (fun i => E i ω) s t : ℝ)) P ∧
      (∫ ω, (poissonStereographicArcCount (fun i => E i ω) s t : ℝ) ∂P) = rate*(t-s) := by
  have hS := poissonStereographic_count_mean P E hE rate hr hl hi s hs
  have hT := poissonStereographic_count_mean P E hE rate hr hl hi t (hs.trans hst)
  have he := poissonStereographic_arc_count_ae P E rate hr hl hi s t hs hst
  refine ⟨(hT.1.sub hS.1).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hT.1 hS.1,hT.2,hS.2]
  ring

end ProSto.Poisson
