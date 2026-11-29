import ProSto.Brownian.WienerRecapScalarVectorTyping

/-! A precise limitation of scalar-energy notation for vector Gaussian
laws with a scalar Brownian integrator. This is not a declaration that the
ambiguous archived notation is a false source theorem. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace BigOperators Topology
namespace ProSto.Brownian
noncomputable section

def wienerRecapSecondAxisCoordinates (i : Fin 2) : SourceWienerHilbert :=
  if i=1 then sourceWienerTimeVector 1 else 0

def wienerRecapSecondAxisInput : ℝ → EuclideanSpace ℝ (Fin 2) :=
  wienerRecapVectorOfCoordinates wienerRecapSecondAxisCoordinates

lemma wienerRecapSecondAxisInput_memLp : MemLp wienerRecapSecondAxisInput 2 sourceWienerTimeMeasure :=
  wienerRecapVectorOfCoordinates_memLp _

lemma wienerRecapSecondAxisCoordinate (i : Fin 2) :
    wienerRecapCoordinate wienerRecapSecondAxisInput_memLp i=wienerRecapSecondAxisCoordinates i :=
  wienerRecapVectorOfCoordinates_coordinate _ i

lemma wienerRecapSecondAxisGram (i j : Fin 2) :
    (∫ t, wienerRecapSecondAxisInput t i*wienerRecapSecondAxisInput t j ∂sourceWienerTimeMeasure)=
      if i=1 ∧ j=1 then 1 else 0 := by
  rw [← wienerRecapCoordinate_inner wienerRecapSecondAxisInput_memLp i j,
    wienerRecapSecondAxisCoordinate,wienerRecapSecondAxisCoordinate]
  by_cases hi : i=1 <;> by_cases hj : j=1
  · simpa only [wienerRecapSecondAxisCoordinates,hi,hj,ite_true,and_self,NNReal.coe_one,min_self]
      using sourceWienerTimeVector_inner 1 1
  · simp [wienerRecapSecondAxisCoordinates,hi,hj]
  · simp [wienerRecapSecondAxisCoordinates,hi,hj]
  · simp [wienerRecapSecondAxisCoordinates,hi,hj]

lemma wienerRecapSecondAxisEnergy :
    (∫ t, ‖wienerRecapSecondAxisInput t‖^2 ∂sourceWienerTimeMeasure)=1 := by
  rw [wienerRecapVector_energy_trace wienerRecapSecondAxisInput_memLp]
  simp [wienerRecapSecondAxisGram,Fin.sum_univ_two]

/-- Genuine vector integrals on the SAME actual scalar Wiener space have
energy1 but different distributions. Thus no scalar-energy-only law map
can describe every such vector integral. -/
theorem wienerRecap_same_energy_distinct_vector_laws :
    let P := sourceWienerMeasure 1
    let B := wienerRecapCanonicalScalar
    let hB := wienerRecapCanonicalScalar_isBrownian
    let I := wienerRecapVectorIntegral P B hB wienerRecapBoundaryInput_memLp
    let J := wienerRecapVectorIntegral P B hB wienerRecapSecondAxisInput_memLp
    (∫ t, ‖wienerRecapBoundaryInput t‖^2 ∂sourceWienerTimeMeasure)=1 ∧
    (∫ t, ‖wienerRecapSecondAxisInput t‖^2 ∂sourceWienerTimeMeasure)=1 ∧
    Measure.map I P ≠ Measure.map J P := by
  dsimp only
  refine ⟨wienerRecapBoundaryEnergy,wienerRecapSecondAxisEnergy,?_⟩
  intro he
  let P := sourceWienerMeasure 1
  let B := wienerRecapCanonicalScalar
  let hB := wienerRecapCanonicalScalar_isBrownian
  let I := wienerRecapVectorIntegral P B hB wienerRecapBoundaryInput_memLp
  let J := wienerRecapVectorIntegral P B hB wienerRecapSecondAxisInput_memLp
  have hid : IdentDistrib I J P P :=
    ⟨(wienerRecapVectorIntegral_memLp P B hB _).aestronglyMeasurable.aemeasurable,
      (wienerRecapVectorIntegral_memLp P B hB _).aestronglyMeasurable.aemeasurable,he⟩
  have hs := (hid.comp ((PiLp.continuous_apply (p := (2 : ℝ≥0∞)) (β := fun _ : Fin 2 => ℝ) 0).measurable.pow_const 2)).integral_eq
  have hI : (∫ ω, (I ω 0)^2 ∂P)=1 := by
    change (∫ ω, (sourceWienerVariable P B hB (wienerRecapCoordinate wienerRecapBoundaryInput_memLp 0) ω)^2 ∂P)=1
    simp_rw [pow_two]
    rw [sourceWienerIntegral_product_integral,wienerRecapBoundaryCoordinate]
    simpa [wienerRecapBoundaryCoordinates] using sourceWienerTimeVector_inner 1 1
  have hJ : (∫ ω, (J ω 0)^2 ∂P)=0 := by
    change (∫ ω, (sourceWienerVariable P B hB (wienerRecapCoordinate wienerRecapSecondAxisInput_memLp 0) ω)^2 ∂P)=0
    simp_rw [pow_two]
    rw [sourceWienerIntegral_product_integral,wienerRecapSecondAxisCoordinate]
    simp [wienerRecapSecondAxisCoordinates]
  change (∫ ω, (I ω 0)^2 ∂P)=(∫ ω, (J ω 0)^2 ∂P) at hs
  rw [hI,hJ] at hs
  norm_num at hs

theorem wienerRecap_no_energy_only_vector_law :
    ¬ ∃ L : ℝ → Measure (EuclideanSpace ℝ (Fin 2)),
      ∀ (g : ℝ → EuclideanSpace ℝ (Fin 2)) (hg : MemLp g 2 sourceWienerTimeMeasure),
        Measure.map (wienerRecapVectorIntegral (sourceWienerMeasure 1) wienerRecapCanonicalScalar
          wienerRecapCanonicalScalar_isBrownian hg) (sourceWienerMeasure 1)=
          L (∫ t, ‖g t‖^2 ∂sourceWienerTimeMeasure) := by
  rintro ⟨L,hL⟩
  have hI := hL wienerRecapBoundaryInput wienerRecapBoundaryInput_memLp
  have hJ := hL wienerRecapSecondAxisInput wienerRecapSecondAxisInput_memLp
  rw [wienerRecapBoundaryEnergy] at hI
  rw [wienerRecapSecondAxisEnergy] at hJ
  exact wienerRecap_same_energy_distinct_vector_laws.2.2 (hI.trans hJ.symm)

end
end ProSto.Brownian
