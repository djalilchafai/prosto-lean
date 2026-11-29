import ProSto.Conditioning.GaltonWatsonFixedPrefixIntegrability

/-! The expectation of a fixed prefix of z iid offspring coordinates is z
times the one-offspring mean. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_fixed_prefix_mean
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n z : ℕ) :
    (∫ ω : GaltonWatsonOffspringArray,
      (galtonWatsonRowPrefixSum z n ω : ℝ) ∂galtonWatsonOffspringArrayLaw μ) =
      (z : ℝ) * ∫ k : ℕ, (k : ℝ) ∂μ := by
  have hsumEq : (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonRowPrefixSum z n ω : ℝ)) =
      fun ω => ∑ k ∈ Finset.range z, (ω n k : ℝ) := by
    funext ω
    simp [galtonWatsonRowPrefixSum, Nat.cast_sum]
  rw [hsumEq, integral_finset_sum]
  · rw [show (∑ k ∈ Finset.range z,
        ∫ ω : GaltonWatsonOffspringArray, (ω n k : ℝ)
          ∂galtonWatsonOffspringArrayLaw μ) =
        ∑ _k ∈ Finset.range z, (∫ k : ℕ, (k : ℝ) ∂μ) by
      apply Finset.sum_congr rfl
      intro k hk
      have hcoord := galtonWatson_scalar_coordinate_law μ n k
      have hcastmeas : AEStronglyMeasurable (fun j : ℕ => (j : ℝ))
          (Measure.map (fun ω : GaltonWatsonOffspringArray => ω n k)
            (galtonWatsonOffspringArrayLaw μ)) := by
        rw [hcoord]
        exact hμ.aestronglyMeasurable
      calc
        (∫ ω : GaltonWatsonOffspringArray, (ω n k : ℝ)
            ∂galtonWatsonOffspringArrayLaw μ) =
          ∫ j : ℕ, (j : ℝ) ∂Measure.map
            (fun ω : GaltonWatsonOffspringArray => ω n k)
              (galtonWatsonOffspringArrayLaw μ) :=
          (integral_map
            (φ := fun ω : GaltonWatsonOffspringArray => ω n k)
            (f := fun j : ℕ => (j : ℝ))
            ((measurable_pi_apply k).comp (measurable_pi_apply n)).aemeasurable
            hcastmeas).symm
        _ = ∫ j : ℕ, (j : ℝ) ∂μ := by rw [hcoord]]
    simp [Finset.sum_const, nsmul_eq_mul]
  · intro k hk
    have hcoord : Integrable (fun ω : GaltonWatsonOffspringArray =>
        (ω n k : ℝ)) (galtonWatsonOffspringArrayLaw μ) := by
      have hm : Measure.map (fun ω : GaltonWatsonOffspringArray => ω n k)
          (galtonWatsonOffspringArrayLaw μ) = μ :=
        galtonWatson_scalar_coordinate_law μ n k
      have hmap : Integrable (fun j : ℕ => (j : ℝ))
          (Measure.map (fun ω : GaltonWatsonOffspringArray => ω n k)
            (galtonWatsonOffspringArrayLaw μ)) := by
        rw [hm]
        exact hμ
      exact hmap.comp_measurable
        ((measurable_pi_apply k).comp (measurable_pi_apply n))
    exact hcoord

end ProSto.Conditioning
