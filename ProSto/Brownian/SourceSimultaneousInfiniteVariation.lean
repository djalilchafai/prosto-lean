import ProSto.Brownian.BmvarFullSourceTheorem
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Brownian paths have infinite variation simultaneously on all intervals of positive length. -/
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace ProSto.Brownian

theorem brownian_simultaneous_infinite_variation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ u v : ℝ, 0 ≤ u → u < v →
      eVariationOn (fun t : ℝ => B t.toNNReal ω) (Icc u v) = ⊤ := by
  have hr (p q : ℚ) : ∀ᵐ ω ∂P, 0 ≤ (p : ℝ) → (p : ℝ) < q →
      eVariationOn (fun t : ℝ => B t.toNNReal ω) (Icc (p : ℝ) q) = ⊤ := by
    by_cases hp : 0 ≤ (p : ℝ)
    · by_cases hpq : (p : ℝ) < q
      · filter_upwards [bmvar_source_infinite_variation hB p q hp hpq] with ω hω
        intro _ _
        let f := fun t : ℝ => B t.toNNReal ω
        change eVariationOn f _ = ⊤
        by_contra h
        obtain ⟨δ,hδ⟩ := hω ((eVariationOn f (Icc (p:ℝ) q)).toReal + 1)
        have hle := eVariationOn.sum_le_of_monotoneOn_Iic (f := f)
          (δ.point_monotone.monotoneOn (Iic δ.numSteps)) δ.point_in_interval
        have hle' : ENNReal.ofReal (brownianPartitionVariation (fun t => B t.toNNReal) δ ω) ≤
            eVariationOn f (Icc (p:ℝ) q) := by
          simpa only [brownianPartitionVariation, ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _),
            edist_dist, Real.dist_eq, f] using hle
        have hbound := (ENNReal.ofReal_le_iff_le_toReal h).mp hle'
        linarith
      · exact ae_of_all _ fun _ _ h => (hpq h).elim
    · exact ae_of_all _ fun _ h => (hp h).elim
  filter_upwards [ae_all_iff.mpr fun p => ae_all_iff.mpr (hr p)] with ω hω
  intro u v hu huv
  obtain ⟨p,hup,hpv⟩ := exists_rat_btwn huv
  obtain ⟨q,hpq,hqv⟩ := exists_rat_btwn hpv
  have hh := eVariationOn.mono (fun t : ℝ => B t.toNNReal ω)
    (Icc_subset_Icc hup.le hqv.le)
  rw [hω p q (hu.trans hup.le) hpq] at hh
  exact top_unique hh

end ProSto.Brownian
