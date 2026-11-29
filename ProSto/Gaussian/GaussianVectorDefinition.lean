import ProSto.Gaussian.GaussianCovarianceMatrixConstruction

/-!
The three clauses of ch-gaussiennes.tex:79–157, including the canonical iid
construction. These statements are about the distribution μ of the original
random vector; the final theorem specializes to μ = P.map X.
-/

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped RealInnerProductSpace NNReal MatrixOrder

namespace ProSto.Gaussian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Source (i): every scalar linear test has a (possibly degenerate) real
Gaussian distribution. -/
def GaussianScalarTests (μ : Measure (EuclideanSpace ℝ n)) : Prop :=
  ∀ t : EuclideanSpace ℝ n, ∃ a : ℝ, ∃ v : ℝ≥0,
    μ.map (fun x => inner ℝ t x) = gaussianReal a v

/-- Source (ii), with a positive semidefinite matrix, including singular ones. -/
def GaussianCharacteristicParameters (μ : Measure (EuclideanSpace ℝ n))
    (m : EuclideanSpace ℝ n) (K : Matrix n n ℝ) : Prop :=
  K.PosSemidef ∧ ∀ t : EuclideanSpace ℝ n,
    charFun μ t = Complex.exp (inner ℝ t m * Complex.I -
      (t.ofLp ⬝ᵥ K *ᵥ t.ofLp : ℝ) / 2)

/-- Source (iii), realized on the actual product space of iid standard real
normal coordinates. The independent-coordinate and marginal-law assertions
for this probability space are proved below. -/
def GaussianAffineIidLaw (μ : Measure (EuclideanSpace ℝ n)) : Prop :=
  ∃ m : EuclideanSpace ℝ n, ∃ A : Matrix n n ℝ,
    μ = (Measure.pi (fun _ : n => gaussianReal 0 1)).map
      (fun z => m + Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 z))

omit [DecidableEq n] in
theorem gaussianScalarTests_isGaussian {μ : Measure (EuclideanSpace ℝ n)}
    (h : GaussianScalarTests μ) : IsGaussian μ := by
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  obtain ⟨a, v, hv⟩ := h ((toDual ℝ _).symm L)
  refine ⟨a, v, ?_⟩
  convert hv using 1
  congr 1
  funext x
  change L x = (toDual ℝ _) ((toDual ℝ _).symm L) x
  rw [(toDual ℝ _).apply_symm_apply]

omit [DecidableEq n] in
theorem gaussianScalarTests_of_isGaussian (μ : Measure (EuclideanSpace ℝ n))
    [IsGaussian μ] : GaussianScalarTests μ := by
  intro t
  exact ⟨μ[fun x => inner ℝ t x], (Var[fun x => inner ℝ t x; μ]).toNNReal,
    IsGaussian.map_eq_gaussianReal (μ := μ) (toDual ℝ _ t)⟩

/-- (i) → (ii). The parameters are constructed from the actual mean and
covariance, following the scalar Gaussian argument in the source. -/
theorem gaussianScalarTests_characteristic {μ : Measure (EuclideanSpace ℝ n)}
    (h : GaussianScalarTests μ) :
    GaussianCharacteristicParameters μ (∫ x, x ∂μ) (gaussianCovarianceMatrix μ) := by
  let : IsGaussian μ := gaussianScalarTests_isGaussian h
  refine ⟨gaussianCovarianceMatrix_posSemidef μ, ?_⟩
  intro t
  rw [IsGaussian.charFun_eq', gaussianCovarianceMatrix_bilinear]
  rfl

/-- Characteristic uniqueness identifies the law with the square-root
construction, rather than assuming an affine-law contract. -/
theorem gaussianCharacteristic_canonicalLaw {μ : Measure (EuclideanSpace ℝ n)}
    [IsProbabilityMeasure μ] {m : EuclideanSpace ℝ n} {K : Matrix n n ℝ}
    (h : GaussianCharacteristicParameters μ m K) :
    μ = multivariateGaussian m K := by
  apply Measure.ext_of_charFun
  funext t
  rw [h.2 t, charFun_multivariateGaussian h.1]

/-- (ii) → (iii): use the positive semidefinite square root and a genuine
product of standard normal coordinates. -/
theorem gaussianCharacteristic_affineIid {μ : Measure (EuclideanSpace ℝ n)}
    [IsProbabilityMeasure μ] {m : EuclideanSpace ℝ n} {K : Matrix n n ℝ}
    (h : GaussianCharacteristicParameters μ m K) : GaussianAffineIidLaw μ := by
  refine ⟨m, CFC.sqrt K, ?_⟩
  rw [gaussianCharacteristic_canonicalLaw h, multivariateGaussian,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

omit [DecidableEq n] in
/-- The coordinates used in (iii) really are independent. -/
theorem gaussianAffineIid_coordinates_independent :
    iIndepFun (fun i (z : n → ℝ) => z i)
      (Measure.pi (fun _ : n => gaussianReal 0 1)) := by
  exact iIndepFun_pi (X := fun _ : n => id) (fun _ => aemeasurable_id)

omit [DecidableEq n] in
/-- Each coordinate used in (iii) has precisely N(0,1) law. -/
theorem gaussianAffineIid_coordinate_law (i : n) :
    HasLaw (fun z : n → ℝ => z i) (gaussianReal 0 1)
      (Measure.pi (fun _ : n => gaussianReal 0 1)) := by
  exact ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : n => gaussianReal 0 1) i).map_eq⟩

/-- (iii) → (i): affine combinations of the independent normal coordinates
are Gaussian. This includes the empty-dimensional product. -/
theorem gaussianAffineIid_scalarTests {μ : Measure (EuclideanSpace ℝ n)}
    (h : GaussianAffineIidLaw μ) : GaussianScalarTests μ := by
  obtain ⟨m, A, rfl⟩ := h
  have heq : (Measure.pi (fun _ : n => gaussianReal 0 1)).map
      (fun z => m + Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 z)) =
      (stdGaussian (EuclideanSpace ℝ n)).map
        (fun z => m + Matrix.toEuclideanCLM (𝕜 := ℝ) A z) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [heq]
  have heq' : (fun z => m + Matrix.toEuclideanCLM (𝕜 := ℝ) A z) =
      (fun z => m + z) ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) A := rfl
  rw [heq', ← Measure.map_map (by fun_prop) (by fun_prop)]
  exact gaussianScalarTests_of_isGaussian _

/-- All three original clauses, with the implications in source order. -/
theorem gaussianVector_three_clauses (μ : Measure (EuclideanSpace ℝ n))
    [IsProbabilityMeasure μ] :
    (GaussianScalarTests μ ↔ ∃ m K, GaussianCharacteristicParameters μ m K) ∧
    ((∃ m K, GaussianCharacteristicParameters μ m K) ↔ GaussianAffineIidLaw μ) ∧
    (GaussianAffineIidLaw μ ↔ GaussianScalarTests μ) := by
  have h₁ : GaussianScalarTests μ → ∃ m K, GaussianCharacteristicParameters μ m K :=
    fun h => ⟨_, _, gaussianScalarTests_characteristic h⟩
  have h₂ : (∃ m K, GaussianCharacteristicParameters μ m K) → GaussianAffineIidLaw μ := by
    rintro ⟨m, K, h⟩
    exact gaussianCharacteristic_affineIid h
  have h₃ := gaussianAffineIid_scalarTests (μ := μ)
  exact ⟨⟨h₁, fun h => h₃ (h₂ h)⟩, ⟨h₂, fun h => h₁ (h₃ h)⟩,
    ⟨h₃, fun h => h₂ (h₁ h)⟩⟩

/-- The characteristic parameters are the actual vector mean and the actual
coordinate covariances. -/
theorem gaussianCharacteristic_actualParameters {μ : Measure (EuclideanSpace ℝ n)}
    [IsProbabilityMeasure μ] {m : EuclideanSpace ℝ n} {K : Matrix n n ℝ}
    (h : GaussianCharacteristicParameters μ m K) :
    (∫ x, x ∂μ) = m ∧
    ∀ i j, covariance (fun x => x i) (fun x => x j) μ = K i j := by
  rw [gaussianCharacteristic_canonicalLaw h]
  exact ⟨integral_id_multivariateGaussian, covariance_eval_multivariateGaussian h.1⟩

/-- The law depends only on the two parameters. -/
theorem gaussianCharacteristic_uniqueLaw {μ ν : Measure (EuclideanSpace ℝ n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m : EuclideanSpace ℝ n} {K : Matrix n n ℝ}
    (hμ : GaussianCharacteristicParameters μ m K)
    (hν : GaussianCharacteristicParameters ν m K) : μ = ν := by
  rw [gaussianCharacteristic_canonicalLaw hμ, gaussianCharacteristic_canonicalLaw hν]

/-- An arbitrary iid standard-normal vector law, with independence and each
marginal law written explicitly. The realization space is the vector value
space itself, so no arbitrary auxiliary probability space is required. -/
def GaussianAffineIidRepresentation (μ : Measure (EuclideanSpace ℝ n)) : Prop :=
  ∃ (m : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (Q : Measure (n → ℝ)),
    IsProbabilityMeasure Q ∧ iIndepFun (fun i (z : n → ℝ) => z i) Q ∧
    (∀ i, HasLaw (fun z : n → ℝ => z i) (gaussianReal 0 1) Q) ∧
    μ = Q.map (fun z => m + Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 z))

theorem gaussianAffineIidRepresentation_iff {μ : Measure (EuclideanSpace ℝ n)} :
    GaussianAffineIidRepresentation μ ↔ GaussianAffineIidLaw μ := by
  constructor
  · rintro ⟨m, A, Q, hQ, hind, hlaw, hμ⟩
    have hprod : Q = Measure.pi (fun _ : n => gaussianReal 0 1) := by
      have hh := hind.map_fun_eq_pi_map (fun i => (hlaw i).aemeasurable)
      change Q.map id = _ at hh
      simpa only [Measure.map_id, (hlaw _).map_eq] using hh
    exact ⟨m, A, hprod ▸ hμ⟩
  · rintro ⟨m, A, hμ⟩
    exact ⟨m, A, _, inferInstance, gaussianAffineIid_coordinates_independent,
      gaussianAffineIid_coordinate_law, hμ⟩

/-- Source theorem for an original measurable random vector on a probability
space. Clause (iii) explicitly gives iid N(0,1) coordinates. -/
theorem gaussianRandomVector_three_clauses
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ n) (hX : Measurable X) :
    ((∀ t : EuclideanSpace ℝ n, ∃ a : ℝ, ∃ v : ℝ≥0,
        HasLaw (fun ω => inner ℝ t (X ω)) (gaussianReal a v) P) ↔
      ∃ m K, GaussianCharacteristicParameters (P.map X) m K) ∧
    ((∃ m K, GaussianCharacteristicParameters (P.map X) m K) ↔
      GaussianAffineIidRepresentation (P.map X)) ∧
    (GaussianAffineIidRepresentation (P.map X) ↔
      ∀ t : EuclideanSpace ℝ n, ∃ a : ℝ, ∃ v : ℝ≥0,
        HasLaw (fun ω => inner ℝ t (X ω)) (gaussianReal a v) P) := by
  have hs : (∀ t : EuclideanSpace ℝ n, ∃ a : ℝ, ∃ v : ℝ≥0,
      HasLaw (fun ω => inner ℝ t (X ω)) (gaussianReal a v) P) ↔
      GaussianScalarTests (P.map X) := by
    constructor
    · intro h t
      obtain ⟨a, v, hv⟩ := h t
      refine ⟨a, v, ?_⟩
      rw [Measure.map_map (by fun_prop) hX]
      exact hv.map_eq
    · intro h t
      obtain ⟨a, v, hv⟩ := h t
      refine ⟨a, v, ⟨(by fun_prop : Measurable (fun ω => inner ℝ t (X ω))).aemeasurable, ?_⟩⟩
      rw [Measure.map_map (by fun_prop) hX] at hv
      exact hv
  simpa only [← hs, ← gaussianAffineIidRepresentation_iff] using
    gaussianVector_three_clauses (P.map X)

/-- Mean and covariance of the original random vector, rather than just the
identity random variable on its distribution space. -/
theorem gaussianRandomVector_actualParameters
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ n) (hX : Measurable X)
    {m : EuclideanSpace ℝ n} {K : Matrix n n ℝ}
    (h : GaussianCharacteristicParameters (P.map X) m K) :
    (∫ ω, X ω ∂P) = m ∧
    ∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) P = K i j := by
  have hp := gaussianCharacteristic_actualParameters h
  refine ⟨?_, ?_⟩
  · rw [integral_map hX.aemeasurable (by fun_prop)] at hp
    exact hp.1
  · intro i j
    calc
      _ = covariance (fun x : EuclideanSpace ℝ n => x i) (fun x => x j) (P.map X) :=
        (covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable).symm
      _ = K i j := hp.2 i j

/-- The square root in the construction is an actual Gram factor, including
rank-deficient K and the zero-dimensional case. -/
theorem gaussianCharacteristic_squareRoot_factor
    {μ : Measure (EuclideanSpace ℝ n)} {m : EuclideanSpace ℝ n}
    {K : Matrix n n ℝ} (h : GaussianCharacteristicParameters μ m K) :
    CFC.sqrt K * (CFC.sqrt K).transpose = K := by
  have hA : (CFC.sqrt K).PosSemidef := (CFC.sqrt_nonneg K).posSemidef
  have hAT : (CFC.sqrt K).transpose = CFC.sqrt K := by
    simpa using hA.isHermitian.eq
  rw [hAT, CFC.sqrt_mul_sqrt_self K h.1.nonneg]

/-- Source (iii) can start with iid normals on any probability space. Their
joint law is proved to be the product law, then every affine linear test is
Gaussian. No affine-law or covariance contract is assumed. -/
theorem gaussianAffineIid_arbitrary_realization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → n → ℝ) (hZ : Measurable Z)
    (hind : iIndepFun (fun i ω => Z ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 1) P)
    (m : EuclideanSpace ℝ n) (A : Matrix n n ℝ) :
    GaussianScalarTests (P.map (fun ω => m +
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (Z ω)))) := by
  have hzlaw : P.map Z = Measure.pi (fun _ : n => gaussianReal 0 1) := by
    have hh := hind.map_fun_eq_pi_map (fun i => (hlaw i).aemeasurable)
    simpa only [(hlaw _).map_eq] using hh
  apply gaussianAffineIid_scalarTests
  refine ⟨m, A, ?_⟩
  rw [← hzlaw, Measure.map_map (by fun_prop) hZ]
  rfl

/-- All PSD matrices occur as actual covariance matrices of Gaussian vectors,
with arbitrary prescribed mean. -/
theorem gaussianVector_exists_mean_covariance (m : EuclideanSpace ℝ n)
    (K : Matrix n n ℝ) (hK : K.PosSemidef) :
    ∃ μ : Measure (EuclideanSpace ℝ n), IsProbabilityMeasure μ ∧
      GaussianScalarTests μ ∧ (∫ x, x ∂μ) = m ∧
      ∀ i j, covariance (fun x => x i) (fun x => x j) μ = K i j := by
  exact ⟨multivariateGaussian m K, inferInstance,
    gaussianScalarTests_of_isGaussian _, integral_id_multivariateGaussian,
    covariance_eval_multivariateGaussian hK⟩

end ProSto.Gaussian
