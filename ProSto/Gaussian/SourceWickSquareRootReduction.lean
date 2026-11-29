import ProSto.Gaussian.WickPairingWeightFibers

/-! Square-root transport and multilinear reduction to the coordinate identities
in the first proof of Wick's formula, French lines 622–630. -/

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder
noncomputable section
namespace ProSto.Gaussian

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem standard_product_expansion {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → E[d] →L[ℝ] ℝ) :
    (∫ z, ∏ i, F i z ∂stdGaussian (E[d])) =
      ∑ j : I → Fin d, (∏ i, F i (EuclideanSpace.basisFun (Fin d) ℝ (j i))) *
        ∫ z : E[d], ∏ i, z (j i) ∂stdGaussian (E[d]) := by
  classical
  let a i k := F i (EuclideanSpace.basisFun (Fin d) ℝ k)
  have hf (i : I) (z : E[d]) : F i z = ∑ k, a i k * z k := by
    have hz : (∑ k, z k • EuclideanSpace.basisFun (Fin d) ℝ k) = z := by
      simpa [EuclideanSpace.inner_single_left] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' z
    simpa [a, mul_comm] using congrArg (F i) hz.symm
  have hi (j : I → Fin d) : Integrable (fun z : E[d] => ∏ i, z (j i)) (stdGaussian _) :=
    wick_linearForm_product_integrable (X := id)
      (P := stdGaussian (E[d])) ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
      Finset.univ (fun i => EuclideanSpace.proj (j i))
  change _ = ∑ j : I → Fin d, (∏ i, a i (j i)) * _
  have hprod (z : E[d]) : (∏ i, F i z) = ∑ j : I → Fin d, (∏ i, a i (j i)) * ∏ i, z (j i) := by
    simp_rw [hf, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul, a]

private theorem pairing_expansion {d n : ℕ} (P : WickPairing (2 * n))
    (a : Fin (2 * n) → Fin d → ℝ) (C : Fin d → Fin d → ℝ) (hs : ∀ u v, C u v = C v u) :
    let H := fun i j => ∑ b : Fin 2 → Fin d, (a i (b 0) * a j (b 1)) * C (b 0) (b 1)
    ∀ _hH : ∀ i j, H i j = H j i, wickPairingWeight P H =
      ∑ j : Fin (2 * n) → Fin d, (∏ i, a i (j i)) *
        wickPairingWeight P (fun u v => C (j u) (j v)) := by
  classical
  intro H hH
  have hc : 0 < Fintype.card (WickPairingDecoration n P) := by
    rw [wickPairingDecoration_card]; positivity
  let D := Classical.choice (Fintype.card_pos_iff.mp hc)
  let e := wickPairingDecorationFlatten n P D
  rw [← wickPairingDecorationFlatten_weight n P D H hH]
  simp_rw [← wickPairingDecorationFlatten_weight n P D _ (fun u v => hs _ _)]
  change (∏ r : Fin n, H (e (r, 0)) (e (r, 1))) = _
  simp only [H, Fintype.prod_sum]
  symm
  let b : (Fin (2 * n) → Fin d) ≃ (Fin n → Fin 2 → Fin d) :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  apply Fintype.sum_equiv b
  intro j
  change (∏ i, a i (j i)) * (∏ r : Fin n, C (j (e (r, 0))) (j (e (r, 1)))) = _
  rw [← e.prod_comp (fun i => a i (j i)), Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two, ← Finset.prod_mul_distrib]
  rfl

/-- If Wick's identity holds for every list of standard-Gaussian coordinate
projections, it holds for all real linear forms of the given centered Gaussian
vector. The transport uses the PSD square root of its actual covariance. -/
theorem wick_source_square_root_coordinate_reduction
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → E[d]) (hm : Measurable X)
    (hg : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0)
    (n : ℕ)
    (hcoord : ∀ j : Fin (2 * n) → Fin d,
      (∫ z : E[d], ∏ i, z (j i) ∂stdGaussian (E[d])) =
        ∑ A : WickPairing (2 * n), wickPairingWeight A
          (fun u v => ∫ z : E[d], z (j u) * z (j v) ∂stdGaussian (E[d])))
    (f : Fin (2 * n) → E[d] →ₗ[ℝ] ℝ) :
    (∫ ω, ∏ i, f i (X ω) ∂P) = ∑ A : WickPairing (2 * n), wickPairingWeight A
      (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P) := by
  classical
  let μ := stdGaussian (E[d])
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianCovarianceMatrix (P.map X)))
  have hpar := gaussianScalarTests_characteristic hg
  have hmean : (∫ x, x ∂P.map X) = 0 :=
    (integral_map hm.aemeasurable (f := fun x => x) (by fun_prop)).trans hc
  rw [hmean] at hpar
  have hmap : P.map X = μ.map T := by
    rw [gaussianCharacteristic_canonicalLaw hpar, multivariateGaussian]
    simp [μ, T]
  have transport (g : E[d] → ℝ) (h : Continuous g) :
      (∫ ω, g (X ω) ∂P) = ∫ z, g (T z) ∂μ := by
    rw [← integral_map hm.aemeasurable h.aestronglyMeasurable, hmap,
      integral_map T.continuous.aemeasurable h.aestronglyMeasurable]
  let F i := (f i).toContinuousLinearMap.comp T
  let a i k := F i (EuclideanSpace.basisFun (Fin d) ℝ k)
  let C (u v : Fin d) := ∫ z : E[d], z u * z v ∂μ
  have cs (u v : Fin d) : C u v = C v u := by simp [C, mul_comm]
  let H i j := ∫ z : E[d], F i z * F j z ∂μ
  have hpair (i j : Fin (2 * n)) : (∫ ω, f i (X ω) * f j (X ω) ∂P) = H i j :=
    transport (fun x => f i x * f j x) ((f i).continuous_of_finiteDimensional.mul
      (f j).continuous_of_finiteDimensional)
  have hex (i j : Fin (2 * n)) : H i j =
      ∑ b : Fin 2 → Fin d, (a i (b 0) * a j (b 1)) * C (b 0) (b 1) := by
    simpa [H, μ, a, C, Fin.prod_univ_two] using standard_product_expansion ![F i, F j]
  have hweight (A : WickPairing (2 * n)) : wickPairingWeight A H =
      ∑ j : Fin (2 * n) → Fin d, (∏ i, a i (j i)) *
        wickPairingWeight A (fun u v => C (j u) (j v)) := by
    have hs (i j : Fin (2 * n)) : H i j = H j i := by simp [H, mul_comm]
    rw [show H = _ from funext (fun i => funext (hex i))]
    simp_rw [hex] at hs
    exact pairing_expansion A a C cs hs
  rw [transport (fun x => ∏ i, f i x) (continuous_finsetProd _ (fun i _ =>
    (f i).continuous_of_finiteDimensional))]
  change (∫ z, ∏ i, F i z ∂stdGaussian _) = _
  rw [standard_product_expansion]
  simp_rw [hcoord, Finset.mul_sum, hpair, hweight]
  exact Finset.sum_comm
end ProSto.Gaussian
