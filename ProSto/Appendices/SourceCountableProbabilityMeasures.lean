import ProSto.Appendices.CountableMaximalCoupling
import ProSto.Appendices.CountableProbabilityPairing

/-!
# Original countable probability measures and their mass functions

The source appendix begins with arbitrary probability measures, rather than
mass functions supplied with extra normalization contracts. These bridges
derive the normalization, all-set masses and bounded-test integrals.
-/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Appendices
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceProbabilityMass (μ : Measure E) (x : E) : ℝ := (μ {x}).toReal

def sourceTotalVariation (μ ν : Measure E) : ℝ :=
  sSup (Set.range fun A : Set E => |(μ A).toReal - (ν A).toReal|)

theorem sourceProbabilityMass_hasSum (μ : Measure E) [IsProbabilityMeasure μ] :
    HasSum (sourceProbabilityMass μ) 1 := by
  have hs : (∑' x, μ {x}) = 1 := by
    exact μ.toPMF.tsum_coe
  have ht : Summable (sourceProbabilityMass μ) := ENNReal.summable_toReal (hs ▸ ENNReal.one_ne_top)
  apply ht.hasSum_iff.mpr
  change (∑' x, (μ {x}).toReal) = 1
  rw [← ENNReal.tsum_toReal_eq (fun x => measure_ne_top μ {x}), hs]
  rfl

theorem sourceProbabilityMass_set (μ : Measure E) [IsProbabilityMeasure μ] (A : Set E) :
    countableSetMass (sourceProbabilityMass μ) A = (μ A).toReal := by
  unfold countableSetMass sourceProbabilityMass
  rw [← ENNReal.tsum_toReal_eq (fun x : A => measure_ne_top μ {x.val})]
  congr 1
  rw [tsum_subtype A (fun x => μ {x})]
  exact μ.tsum_indicator_apply_singleton A (Set.to_countable A |>.measurableSet)

theorem sourceTotalVariation_eq_mass (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation μ ν = setSupTotalVariation (sourceProbabilityMass μ) (sourceProbabilityMass ν) := by
  unfold sourceTotalVariation setSupTotalVariation
  simp only [sourceProbabilityMass_set]

theorem sourceProbabilityMeasure_eq (μ : Measure E) [IsProbabilityMeasure μ] :
    countableProbabilityMeasure (sourceProbabilityMass μ) = μ := by
  apply Measure.ext_of_singleton
  intro x
  rw [countableProbabilityMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_eq_single x]
  · simp [sourceProbabilityMass, ENNReal.ofReal_toReal (measure_ne_top μ {x})]
  · intro y hy
    simp [hy]

theorem sourceProbabilityMeasure_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂μ) = countablePairing (sourceProbabilityMass μ) f := by
  calc
    (∫ x, f x ∂μ) = ∫ x, f x ∂countableProbabilityMeasure (sourceProbabilityMass μ) := by
      rw [sourceProbabilityMeasure_eq]
    _ = _ := integral_countableProbabilityMeasure_eq_pairing _ _ (fun _ => ENNReal.toReal_nonneg)
      (sourceProbabilityMass_hasSum μ) C hC hf

end ProSto.Appendices
