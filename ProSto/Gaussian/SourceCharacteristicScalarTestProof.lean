import ProSto.Gaussian.GaussianVectorDefinition

/-! The active scalar-test proof and its archived converse at French lines 130–140. -/
open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped RealInnerProductSpace NNReal
noncomputable section
namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : Measurable X)

include hX

/-- From any PSD pair in the characteristic function, the actual scalar test
has exactly its projected mean and quadratic-form variance. -/
theorem source_characteristic_parameters_scalar_test {m : EuclideanSpace ℝ (Fin n)}
    {K : Matrix (Fin n) (Fin n) ℝ} (h : GaussianCharacteristicParameters (P.map X) m K)
    (t : EuclideanSpace ℝ (Fin n)) :
    charFun (P.map X) t = charFun (P.map (fun ω => inner ℝ t (X ω))) 1 ∧
    HasLaw (fun ω => inner ℝ t (X ω))
      (gaussianReal (inner ℝ t m) (t.ofLp ⬝ᵥ K *ᵥ t.ofLp).toNNReal) P := by
  refine ⟨by simpa only [real_inner_comm t] using charFun_map_eq_charFun_map_inner_one hX.aemeasurable t, ?_⟩
  let μ := multivariateGaussian m K
  let L := toDual ℝ _ t
  have hμ : HasLaw X μ P := ⟨hX.aemeasurable, gaussianCharacteristic_canonicalLaw h⟩
  have hv : Var[L; μ] = t.ofLp ⬝ᵥ K *ᵥ t.ofLp :=
    (covarianceBilin_self (μ := μ) IsGaussian.memLp_two_id t).symm.trans
      (covarianceBilin_multivariateGaussian h.1 t t)
  have hL : HasLaw L (gaussianReal (inner ℝ t m) (t.ofLp ⬝ᵥ K *ᵥ t.ofLp).toNNReal) μ := by
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, hv, L.integral_comp_id_comm IsGaussian.integrable_id]
    simp [μ,L]
  exact hL.fun_comp hμ

/-- For scalar Gaussian tests on the original space the characteristic
parameters are the actual moments. Every coordinate has a Gaussian law and
a second moment, and evaluating each scalar characteristic function at one
gives the vector characteristic function. -/
theorem source_scalar_tests_characteristic_proof
    (htest : ∀ t : EuclideanSpace ℝ (Fin n), ∃ a : ℝ, ∃ v : ℝ≥0,
      HasLaw (fun ω => inner ℝ t (X ω)) (gaussianReal a v) P) :
    let m := ∫ ω, X ω ∂P
    let K := fun i j : Fin n => covariance (fun ω => X ω i) (fun ω => X ω j) P
    (∀ i, HasGaussianLaw (fun ω => X ω i) P ∧ MemLp (fun ω => X ω i) 2 P) ∧
    MemLp X 2 P ∧ GaussianCharacteristicParameters (P.map X) m K ∧
    ∀ t, charFun (P.map X) t = charFun (P.map (fun ω => inner ℝ t (X ω))) 1 ∧
      HasLaw (fun ω => inner ℝ t (X ω))
        (gaussianReal (inner ℝ t m) (t.ofLp ⬝ᵥ K *ᵥ t.ofLp).toNNReal) P := by
  obtain ⟨m,K,h⟩ := (gaussianRandomVector_three_clauses P X hX).1.mp htest
  obtain ⟨hm,hK⟩ := gaussianRandomVector_actualParameters P X hX h
  have hmap : HasLaw X (multivariateGaussian m K) P :=
    ⟨hX.aemeasurable, gaussianCharacteristic_canonicalLaw h⟩
  have hc (i : Fin n) : HasGaussianLaw (fun ω => X ω i) P :=
    hmap.hasGaussianLaw.map_fun (EuclideanSpace.proj i)
  have he : (fun i j : Fin n => covariance (fun ω => X ω i) (fun ω => X ω j) P) = K :=
    funext fun i => funext (hK i)
  dsimp only
  rw [hm,he]
  exact ⟨fun i => ⟨hc i,(hc i).memLp_two⟩,hmap.hasGaussianLaw.memLp_two,h,
    source_characteristic_parameters_scalar_test P X hX h⟩

end ProSto.Gaussian
