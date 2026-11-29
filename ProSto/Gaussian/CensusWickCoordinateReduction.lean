import ProSto.Gaussian.WickFullSourceTheorem
import ProSto.Gaussian.SourceWickPairingMultiplicity

/-!
# Reduction step of the second proof of Wick's formula

Source: `ch-gaussiennes.tex` v2, lines 632–635 (second, combinatorial proof of
theorem `wick`): "En considérant le cas particulier de blocs de coordonnées
identiques, il suffit d'établir la formule de Wick pour `d = 2n` et tout
`n ≥ 1`."

Given a centered Gaussian vector `X` of `ℝ^d` and linear forms
`f₁, …, f_{2n}`, the vector `Y = (f₁(X), …, f_{2n}(X))` of `ℝ^{2n}` is again a
centered Gaussian vector, and `E(∏ f_k(X)) = E(Y₁ ⋯ Y_{2n})`,
`E(f_i(X) f_j(X)) = E(Y_i Y_j)`. Hence the Wick formula with distinct
coordinates in dimension `2n` implies the general formula. Taking
`f_k = e*_{ℓ_k}` (repeated coordinates, the "blocs de coordonnées identiques")
gives the coordinate monomials `x_{ℓ₁} ⋯ x_{ℓ_{2n}}` of the first proof.

Objects: the project's `GaussianScalarTests`, `WickPairing`,
`wickPairingWeight` (same as `wick_full_source_theorem`).
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- The linear map `x ↦ (f₁ x, …, f_m x)` from `ℝ^d` to `ℝ^m`. -/
def censusWickFormsMap {d : Type*} [Fintype d] {m : ℕ}
    (f : Fin m → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    (((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      ∘ₗ LinearMap.pi f)

theorem censusWickFormsMap_apply {d : Type*} [Fintype d] {m : ℕ}
    (f : Fin m → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) (x : EuclideanSpace ℝ d) (k : Fin m) :
    censusWickFormsMap f x k = f k x := rfl

/-- The vector of the `2n` linear forms of a centered Gaussian vector is a
centered Gaussian vector of `ℝ^{2n}` (lines 632–635). -/
theorem census_wick_forms_vector_gaussian_centered
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hG : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0) {m : ℕ}
    (f : Fin m → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    Measurable (fun ω => censusWickFormsMap f (X ω)) ∧
      GaussianScalarTests (P.map (fun ω => censusWickFormsMap f (X ω))) ∧
      (∫ ω, censusWickFormsMap f (X ω) ∂P) = 0 := by
  let L := censusWickFormsMap f
  have hY : Measurable (fun ω => L (X ω)) := L.continuous.measurable.comp hX
  have : IsGaussian (P.map X) := gaussianScalarTests_isGaussian hG
  have hmap : P.map (fun ω => L (X ω)) = (P.map X).map L := by
    rw [Measure.map_map L.continuous.measurable hX]; rfl
  refine ⟨hY, ?_, ?_⟩
  · rw [hmap]
    exact gaussianScalarTests_of_isGaussian _
  · have hint : Integrable X P := by
      have h : Integrable (fun x : EuclideanSpace ℝ d => x) (P.map X) :=
        IsGaussian.integrable_id
      exact (integrable_map_measure h.aestronglyMeasurable hX.aemeasurable).mp h
    change (∫ ω, L (X ω) ∂P) = 0
    rw [L.integral_comp_comm hint, hc, map_zero]

/-- **Reduction step** (lines 632–635): if the Wick formula holds, for the
given `n`, for every centered Gaussian vector of `ℝ^{2n}` and its `2n`
distinct coordinates, then it holds for every centered Gaussian vector of
`ℝ^d` (any finite `d`) and any `2n` linear forms. -/
theorem census_wick_reduction_to_distinct_coordinates
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (hcoord : ∀ Y : Ω → EuclideanSpace ℝ (Fin (2 * n)), Measurable Y →
      GaussianScalarTests (P.map Y) → (∫ ω, Y ω ∂P) = 0 →
      (∫ ω, ∏ i, Y ω i ∂P) =
        ∑ A : WickPairing (2 * n), wickPairingWeight A (fun i j => ∫ ω, Y ω i * Y ω j ∂P))
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hG : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0)
    (f : Fin (2 * n) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    (∫ ω, ∏ i, f i (X ω) ∂P) =
      ∑ A : WickPairing (2 * n),
        wickPairingWeight A (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P) := by
  obtain ⟨hY, hYG, hYc⟩ := census_wick_forms_vector_gaussian_centered P X hX hG hc f
  exact hcoord _ hY hYG hYc

/-- The same reduction for coordinate monomials with repeated coordinates
`x_{ℓ₁} ⋯ x_{ℓ_{2n}}`, `ℓ : {1,…,2n} → {1,…,d}` arbitrary (the "blocs de
coordonnées identiques"; the case reached in the first proof, line 623). -/
theorem census_wick_reduction_repeated_coordinates
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (hcoord : ∀ Y : Ω → EuclideanSpace ℝ (Fin (2 * n)), Measurable Y →
      GaussianScalarTests (P.map Y) → (∫ ω, Y ω ∂P) = 0 →
      (∫ ω, ∏ i, Y ω i ∂P) =
        ∑ A : WickPairing (2 * n), wickPairingWeight A (fun i j => ∫ ω, Y ω i * Y ω j ∂P))
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hG : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0)
    (ℓ : Fin (2 * n) → d) :
    (∫ ω, ∏ i, X ω (ℓ i) ∂P) =
      ∑ A : WickPairing (2 * n),
        wickPairingWeight A (fun i j => ∫ ω, X ω (ℓ i) * X ω (ℓ j) ∂P) :=
  census_wick_reduction_to_distinct_coordinates P n hcoord X hX hG hc
    (fun i => (EuclideanSpace.proj (ℓ i) : EuclideanSpace ℝ d →L[ℝ] ℝ).toLinearMap)

/-- The reduction composed with the existing distinct-coordinate case of the
second proof (`wick_source_coordinate_pairing_multiplicity`, lines 636–664)
yields the general Wick formula along the route of the second proof. -/
theorem census_wick_second_proof_general
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hG : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0)
    (f : Fin (2 * n) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    (∫ ω, ∏ i, f i (X ω) ∂P) =
      ∑ A : WickPairing (2 * n),
        wickPairingWeight A (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P) :=
  census_wick_reduction_to_distinct_coordinates P n
    (fun Y hm hg hYc => (wick_source_coordinate_pairing_multiplicity P n Y hm hg hYc).2)
    X hX hG hc f

end ProSto.Gaussian
