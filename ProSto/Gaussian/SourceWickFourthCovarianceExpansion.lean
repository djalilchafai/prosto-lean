import ProSto.Gaussian.SourceWickOrderedPairings
import ProSto.Gaussian.WickFullSourceTheorem

/-! The three covariance products arising from the four labels in
`ch-gaussiennes.tex`, lines 580–587. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Gaussian

/-- Evaluating the weights on the three unordered partitions of four labels. -/
theorem wick_four_pairing_weights (C : Fin 4 → Fin 4 → ℝ) :
    (∑ A : WickPairing 4, wickPairingWeight A C) =
      C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2 := by
  classical
  let w (b : Finset (Fin 4)) := if h : b.Nonempty then C (b.min' h) (b.max' h) else 0
  let W (A : Finset (Finset (Fin 4))) := ∏ b ∈ A, w b
  have hi : Function.Injective (fun A : WickPairing 4 => A.val.parts) :=
    fun _ _ h => Subtype.ext (Finpartition.ext h)
  change (∑ A : WickPairing 4, W A.val.parts) = _
  rw [← Finset.sum_image (g := fun A : WickPairing 4 => A.val.parts) (f := W)
    (fun _ _ _ _ h => hi h), wick_pairing_four_parts]
  simp +decide [W, w, Finset.sum_insert, Finset.prod_insert, add_assoc]

/-- For arbitrary real linear forms, the fourth mixed moment of a centered
Gaussian vector expands into the three products of their actual covariances. -/
theorem gaussian_four_linear_forms_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (hm : Measurable X)
    (hg : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0)
    (f : Fin 4 → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) :
    let C := fun i j => covariance (fun ω => f i (X ω)) (fun ω => f j (X ω)) P
    (∫ ω, ∏ i, f i (X ω) ∂P) = C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2 := by
  intro C
  have hX : HasGaussianLaw X P := ⟨hm.aemeasurable, gaussianScalarTests_isGaussian hg⟩
  have mean (i : Fin 4) : (∫ ω, f i (X ω) ∂P) = 0 := by
    change (∫ ω, (f i).toContinuousLinearMap (X ω) ∂P) = 0
    rw [(f i).toContinuousLinearMap.integral_comp_comm hX.integrable, hc, map_zero]
  have htwo (i : Fin 4) : MemLp (fun ω => f i (X ω)) 2 P :=
    (hX.map_fun (f i).toContinuousLinearMap).memLp_two
  have hpair (i j : Fin 4) : (∫ ω, f i (X ω) * f j (X ω) ∂P) = C i j := by
    dsimp only [C]
    rw [covariance_eq_sub (htwo i) (htwo j), mean, zero_mul, sub_zero]
    rfl
  calc
    _ = ∑ A : WickPairing 4, wickPairingWeight A
        (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P) :=
      wick_source_even_linearForm_product P X hm hg hc 2 f
    _ = _ := by simp_rw [hpair]; exact wick_four_pairing_weights C

end ProSto.Gaussian
