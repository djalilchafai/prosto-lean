import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import Mathlib.Probability.StrongLaw

/-! Integer-increment averages in the Brownian strong-law decomposition,
French lines 823–833. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace ProSto.Brownian

/-- The unit increments of the original French Brownian path are independent
standard normals. Their strong law supplies the integer term of the displayed
real-time floor decomposition. -/
theorem IsFrenchSourceBrownian.integer_increment_average
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    let d := fun (k : ℕ) ω => X ((k+1 : ℕ) : ℝ≥0) ω - X k ω
    let A := fun (n : ℕ) ω => (∑ k ∈ Finset.range n, d k ω)/(n : ℝ)
    let N := fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊
    iIndepFun d P ∧ (∀ k, HasLaw (d k) (gaussianReal 0 1) P) ∧
    ∀ᵐ ω ∂P, (∀ n : ℕ, A n ω = X n ω/(n : ℝ)) ∧
      Tendsto (fun n => A n ω) atTop (𝓝 0) ∧
      (∀ t : ℝ≥0, X t ω/(t : ℝ) =
        A (N t) ω * ((N t : ℝ)/(t : ℝ)) + (X t ω-X (N t) ω)/(t : ℝ)) ∧
      Tendsto (fun t : ℝ≥0 => A (N t) ω * ((N t : ℝ)/(t : ℝ))) atTop (𝓝 0) := by
  let X := fun t ω => B t ω 0
  let d := fun (k : ℕ) ω => X ((k+1 : ℕ) : ℝ≥0) ω - X k ω
  let N := fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊
  have hX := (hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0).toIsPreBrownianReal
  have hind : iIndepFun d P := hX.hasIndepIncrements.nat (t := fun n : ℕ => (n : ℝ≥0))
    (fun i j hij => Nat.cast_le.mpr hij)
  have hnorm (k : ℕ) : HasLaw (d k) (gaussianReal 0 1) P := by
    simpa [d, X, nndist_eq_nnnorm, Real.nnnorm_of_nonneg, Pi.sub_def] using
      hX.hasLaw_sub ((k : ℝ≥0)+1) k
  have hident (k : ℕ) : IdentDistrib (d k) (d 0) P P :=
    ⟨(hnorm k).aemeasurable, (hnorm 0).aemeasurable, (hnorm k).map_eq.trans (hnorm 0).map_eq.symm⟩
  have hi : Integrable (d 0) P := by
    simpa [d,X,Pi.sub_def] using (hX.integrable_eval 1).sub (hX.integrable_eval 0)
  have hmean : (∫ ω, d 0 ω ∂P) = 0 := by
    simp only [d, Nat.zero_add, Nat.cast_one, Nat.cast_zero]
    change (∫ ω, B 1 ω 0-B 0 ω 0 ∂P) = 0
    rw [integral_sub (hX.integrable_eval _) (hX.integrable_eval _), hX.integral_eval,
      hX.integral_eval, sub_self]
  have hs := strong_law_ae_real d hi (fun _ _ hij => hind.indepFun hij) hident
  rw [hmean] at hs
  have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hf : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp hcoe
  have hr : Tendsto (fun t : ℝ≥0 => (N t : ℝ)/(t : ℝ)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hcoe
  refine ⟨hind, hnorm, ?_⟩
  filter_upwards [h0, hs] with ω hz hω
  have ht (n : ℕ) : (∑ k ∈ Finset.range n, d k ω) = X n ω := by
    have h := Finset.sum_range_sub (fun k : ℕ => X k ω) n
    simpa [d,X,hz] using h
  refine ⟨fun n => by rw [ht], hω, ?_, ?_⟩
  · intro t
    change X t ω/(t : ℝ) = ((∑ k ∈ Finset.range (N t), d k ω)/(N t : ℝ)) *
      ((N t : ℝ)/(t : ℝ)) + (X t ω-X (N t) ω)/(t : ℝ)
    rw [ht]
    by_cases hN : N t = 0
    · simp [hN,X,hz]
    · have hn : (N t : ℝ) ≠ 0 := by exact_mod_cast hN
      field_simp
      ring
  · simpa only [Function.comp_apply, Pi.mul_apply, N, d, X, zero_mul] using (hω.comp hf).mul hr

end ProSto.Brownian
