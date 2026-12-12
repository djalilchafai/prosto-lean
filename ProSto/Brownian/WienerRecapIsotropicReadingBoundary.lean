import ProSto.Brownian.WienerRecapVectorCompletion
import ProSto.Brownian.WienerRecapCanonicalScalar

/-! A precise reading boundary, not an unqualified source-error claim.
For scalar B and vector g the covariance is the Gram matrix; interpreting
the scalar energy as an isotropic covariance matrix is false in dimension 2. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
namespace ProSto.Brownian

def wienerRecapBoundaryCoordinates (i : Fin 2) : SourceWienerHilbert :=
  if i=0 then sourceWienerTimeVector 1 else 0

def wienerRecapBoundaryInput : ℝ → EuclideanSpace ℝ (Fin 2) :=
  wienerRecapVectorOfCoordinates wienerRecapBoundaryCoordinates

lemma wienerRecapBoundaryInput_memLp : MemLp wienerRecapBoundaryInput 2 sourceWienerTimeMeasure :=
  wienerRecapVectorOfCoordinates_memLp _

lemma wienerRecapBoundaryCoordinate (i : Fin 2) :
    wienerRecapCoordinate wienerRecapBoundaryInput_memLp i = wienerRecapBoundaryCoordinates i :=
  wienerRecapVectorOfCoordinates_coordinate _ i

/-- The actual input is the single interval indicator in coordinate zero,
with the other coordinate identically zero, modulo the inherent L2 convention. -/
lemma wienerRecapBoundaryInput_interval :
    wienerRecapBoundaryInput =ᵐ[sourceWienerTimeMeasure]
      fun t => WithLp.toLp 2 (fun i : Fin 2 => if i=0 then
        (if t ∈ Ioc (0 : ℝ) 1 then 1 else 0) else 0) := by
  have hi : (sourceWienerTimeVector 1 : ℝ → ℝ) =ᵐ[sourceWienerTimeMeasure]
      fun t => if t ∈ Ioc (0 : ℝ) 1 then 1 else 0 := by
    have hi := indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
      (hμs := sourceWienerTimeMeasure_Ioc_finite 0 1) (c := (1 : ℝ))
    filter_upwards [hi] with t ht
    change sourceWienerTimeVector 1 t = _
    by_cases hx : t ∈ Ioc (0 : ℝ) 1
    · simpa only [NNReal.coe_zero, NNReal.coe_one, Set.indicator_of_mem hx, ite_true,
        sourceWienerTimeVector, sourceWienerInterval, ite_eq_left hx] using ht
    · simpa only [NNReal.coe_zero, NNReal.coe_one, Set.indicator_of_notMem hx, ite_false,
        sourceWienerTimeVector, sourceWienerInterval, ite_eq_right hx] using ht
  filter_upwards [hi, Lp.coeFn_zero (α := ℝ) (E := ℝ) (p := 2)
    (μ := sourceWienerTimeMeasure)] with t ht hz
  apply PiLp.ext
  intro i
  change (if i=0 then sourceWienerTimeVector 1 else 0) t = _
  by_cases hi : i=0
  · simpa [hi] using ht
  · simp only [hi, ite_false]
    change (0 : SourceWienerHilbert) t=0
    exact hz

lemma wienerRecapBoundaryIntegral_actual :
    wienerRecapVectorIntegral (sourceWienerMeasure 1) wienerRecapCanonicalScalar
      wienerRecapCanonicalScalar_isBrownian wienerRecapBoundaryInput_memLp =ᵐ[sourceWienerMeasure 1]
      fun ω => WithLp.toLp 2 (fun i : Fin 2 => if i=0 then
        wienerRecapCanonicalScalar 1 ω-wienerRecapCanonicalScalar 0 ω else 0) := by
  have hI := sourceWienerIntegral_interval_ae (sourceWienerMeasure 1) wienerRecapCanonicalScalar
    wienerRecapCanonicalScalar_isBrownian (show (0 : ℝ≥0)≤1 by norm_num)
  filter_upwards [hI, Lp.coeFn_zero (α := SourceWienerPath 1) (E := ℝ) (p := 2)
    (μ := sourceWienerMeasure 1)] with ω hω hz
  apply PiLp.ext
  intro i
  change sourceWienerVariable _ _ _ (wienerRecapCoordinate _ i) ω = _
  rw [wienerRecapBoundaryCoordinate]
  by_cases hi : i=0
  · simpa [wienerRecapBoundaryCoordinates, hi, sourceWienerVariable, sourceWienerTimeVector] using hω
  · simp [wienerRecapBoundaryCoordinates, hi, sourceWienerVariable, hz]

lemma wienerRecapBoundaryGram (i j : Fin 2) :
    (∫ t, wienerRecapBoundaryInput t i*wienerRecapBoundaryInput t j ∂sourceWienerTimeMeasure) =
      if i=0 ∧ j=0 then 1 else 0 := by
  rw [← wienerRecapCoordinate_inner wienerRecapBoundaryInput_memLp i j,
    wienerRecapBoundaryCoordinate, wienerRecapBoundaryCoordinate]
  by_cases hi : i=0 <;> by_cases hj : j=0
  · simpa only [wienerRecapBoundaryCoordinates, hi, hj, ite_true, and_self, NNReal.coe_one, min_self] using sourceWienerTimeVector_inner 1 1
  · simp [wienerRecapBoundaryCoordinates,hi,hj]
  · simp [wienerRecapBoundaryCoordinates,hi,hj]
  · simp [wienerRecapBoundaryCoordinates,hi,hj]

lemma wienerRecapBoundaryEnergy : (∫ t, ‖wienerRecapBoundaryInput t‖^2 ∂sourceWienerTimeMeasure)=1 := by
  rw [wienerRecapVector_energy_trace wienerRecapBoundaryInput_memLp]
  simp [wienerRecapBoundaryGram, Fin.sum_univ_two]

/-- A genuine actual canonical-space Gaussian integral with energy one and
covariance diag(1,0), excluding the energy·identity interpretation. -/
theorem wienerRecap_isotropic_reading_boundary :
    let I := wienerRecapVectorIntegral (sourceWienerMeasure 1) wienerRecapCanonicalScalar
      wienerRecapCanonicalScalar_isBrownian wienerRecapBoundaryInput_memLp
    HasGaussianLaw I (sourceWienerMeasure 1) ∧
    (∫ t, ‖wienerRecapBoundaryInput t‖^2 ∂sourceWienerTimeMeasure)=1 ∧
    (∀ i j : Fin 2, covariance (fun ω => I ω i) (fun ω => I ω j) (sourceWienerMeasure 1) =
      if i=0 ∧ j=0 then 1 else 0) ∧
    ¬(∀ i j : Fin 2, covariance (fun ω => I ω i) (fun ω => I ω j) (sourceWienerMeasure 1) =
      (∫ t, ‖wienerRecapBoundaryInput t‖^2 ∂sourceWienerTimeMeasure)*(if i=j then 1 else 0)) := by
  dsimp only
  have hc (i j : Fin 2) := (wienerRecapVectorIntegral_covariance (sourceWienerMeasure 1)
    wienerRecapCanonicalScalar wienerRecapCanonicalScalar_isBrownian wienerRecapBoundaryInput_memLp i j).trans
    (wienerRecapBoundaryGram i j)
  refine ⟨wienerRecapVectorIntegral_gaussian _ _ _ _,wienerRecapBoundaryEnergy,hc,?_⟩
  intro he
  have hz := he 1 1
  rw [hc, wienerRecapBoundaryEnergy] at hz
  norm_num at hz

end ProSto.Brownian
