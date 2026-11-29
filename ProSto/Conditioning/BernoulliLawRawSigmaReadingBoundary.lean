import ProSto.Conditioning.DiscreteBernoulliEventAlgebra
import Mathlib.Probability.Distributions.Bernoulli

/-! A precise reading boundary for ch-conditionnement.tex231–232.

The printed four-event statement is valid for an actual binary-valued
observation, as in `sourceBinaryObservation_comap`. A real variable specified
only by a Bernoulli law need only be binary almost surely. This file derives
that AE statement and gives a coupled nondegenerate original-space example
where the raw generated sigma-algebras differ. It does not call the source
false under its raw-valued reading, or identify raw filtrations modulo null
sets. No completion assumption is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceBernoulli_hasLaw_ae_binary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (p : unitInterval)
    (hY : HasLaw Y (bernoulliMeasure (0 : ℝ) 1 p) P) :
    ∀ᵐ ω ∂P, Y ω=0 ∨ Y ω=1 := by
  have hp : ∀ᵐ x ∂bernoulliMeasure (0 : ℝ) 1 p, x=0 ∨ x=1 := by
    apply ae_iff.mpr
    rw [bernoulliMeasure_apply p (by measurability)]
    simp
  exact (hY.ae_iff (p := fun x : ℝ => x=0 ∨ x=1) (by measurability)).mpr hp

/-- A law-only real observation has an actual raw indicator version on the
same original space. This is AE agreement, not raw sigma-algebra equality. -/
theorem sourceBernoulli_hasLaw_ae_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (p : unitInterval)
    (hY : HasLaw Y (bernoulliMeasure (0 : ℝ) 1 p) P) :
    Y =ᵐ[P] sourceBernoulliObservation (Y ⁻¹' {1}) := by
  filter_upwards [sourceBernoulli_hasLaw_ae_binary p hY] with ω hω
  rcases hω with h|h <;> simp [sourceBernoulliObservation,Set.indicator,h]

def bernoulliRawSigmaHalf : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
def bernoulliRawSigmaProbability : Measure (Fin 5) := bernoulliMeasure 0 1 bernoulliRawSigmaHalf
instance : IsProbabilityMeasure bernoulliRawSigmaProbability := by
  unfold bernoulliRawSigmaProbability
  infer_instance

def bernoulliRawSigmaLawObservation (ω : Fin 5) : ℝ := ω.val
def bernoulliRawSigmaIndicator : Fin 5 → ℝ := sourceBernoulliObservation {1}

lemma bernoulliRawSigmaLawObservation_measurable : Measurable bernoulliRawSigmaLawObservation :=
  measurable_of_countable _
lemma bernoulliRawSigmaIndicator_measurable : Measurable bernoulliRawSigmaIndicator :=
  measurable_of_countable _

lemma bernoulliRawSigmaLawObservation_hasLaw :
    HasLaw bernoulliRawSigmaLawObservation (bernoulliMeasure (0 : ℝ) 1 bernoulliRawSigmaHalf)
      bernoulliRawSigmaProbability := by
  refine ⟨bernoulliRawSigmaLawObservation_measurable.aemeasurable,?_⟩
  rw [bernoulliRawSigmaProbability,map_bernoulliMeasure]
  norm_num [bernoulliRawSigmaLawObservation]

lemma bernoulliRawSigmaIndicator_hasLaw :
    HasLaw bernoulliRawSigmaIndicator (bernoulliMeasure (0 : ℝ) 1 bernoulliRawSigmaHalf)
      bernoulliRawSigmaProbability := by
  refine ⟨bernoulliRawSigmaIndicator_measurable.aemeasurable,?_⟩
  rw [bernoulliRawSigmaProbability,map_bernoulliMeasure]
  norm_num [bernoulliRawSigmaIndicator,sourceBernoulliObservation]

lemma bernoulliRawSigma_coupled_ae :
    bernoulliRawSigmaLawObservation =ᵐ[bernoulliRawSigmaProbability] bernoulliRawSigmaIndicator := by
  classical
  apply ae_iff.mpr
  rw [bernoulliRawSigmaProbability,bernoulliMeasure_apply bernoulliRawSigmaHalf
    (Set.to_countable _).measurableSet]
  norm_num [bernoulliRawSigmaLawObservation,bernoulliRawSigmaIndicator,sourceBernoulliObservation]

lemma bernoulliRawSigma_one_fiber : bernoulliRawSigmaLawObservation ⁻¹' ({1} : Set ℝ)=
    ({1} : Set (Fin 5)) := by
  ext ω
  fin_cases ω <;> norm_num [bernoulliRawSigmaLawObservation]

lemma bernoulliRawSigma_extra_event_measurable :
    MeasurableSet[MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance]
      ({3} : Set (Fin 5)) := by
  have he : bernoulliRawSigmaLawObservation ⁻¹' ({3}:Set ℝ)=({3}:Set (Fin 5)) := by
    ext ω
    fin_cases ω <;> norm_num [bernoulliRawSigmaLawObservation]
  rw [←he]
  exact MeasurableSpace.measurableSet_comap.mpr ⟨{3},measurableSet_singleton 3,rfl⟩

lemma bernoulliRawSigma_extra_event_not_measurable :
    ¬ MeasurableSet[MeasurableSpace.comap bernoulliRawSigmaIndicator inferInstance]
      ({3} : Set (Fin 5)) := by
  intro h
  have hh := (sourceBernoulli_measurable_event_iff ({1}:Set (Fin 5)) {3}).mp h
  rcases hh with h|h|h|h
  · have hh := Set.ext_iff.mp h 3; norm_num at hh
  · have hh := Set.ext_iff.mp h 3; norm_num at hh
  · have hh := Set.ext_iff.mp h 0; norm_num at hh
  · have hh := Set.ext_iff.mp h 0; norm_num at hh

lemma bernoulliRawSigma_comap_ne :
    MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance ≠
      MeasurableSpace.comap bernoulliRawSigmaIndicator inferInstance := by
  intro h
  have hh := bernoulliRawSigma_extra_event_measurable
  rw [h] at hh
  exact bernoulliRawSigma_extra_event_not_measurable hh

lemma bernoulliRawSigma_not_raw_binary :
    ¬ (∀ ω,bernoulliRawSigmaLawObservation ω=0 ∨ bernoulliRawSigmaLawObservation ω=1) := by
  intro h
  have hh := h 3
  norm_num [bernoulliRawSigmaLawObservation] at hh

lemma bernoulliRawSigma_not_single_generator :
    MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance ≠
      MeasurableSpace.generateFrom {bernoulliRawSigmaLawObservation ⁻¹' ({1} : Set ℝ)} := by
  rw [bernoulliRawSigma_one_fiber,← sourceBernoulliObservation_comap]
  exact bernoulliRawSigma_comap_ne

lemma bernoulliRawSigma_extra_event_null : bernoulliRawSigmaProbability ({3}:Set (Fin 5))=0 := by
  classical
  norm_num [bernoulliRawSigmaProbability,bernoulliMeasure_apply,bernoulliRawSigmaHalf]

lemma bernoulliRawSigma_nondegenerate :
    bernoulliRawSigmaProbability {ω | bernoulliRawSigmaLawObservation ω=0}=(1:ℝ≥0∞)/2 ∧
    bernoulliRawSigmaProbability {ω | bernoulliRawSigmaLawObservation ω=1}=(1:ℝ≥0∞)/2 := by
  classical
  constructor <;>
    rw [bernoulliRawSigmaProbability,bernoulliMeasure_apply _ (Set.to_countable _).measurableSet] <;>
    norm_num [bernoulliRawSigmaLawObservation] <;>
    rw [← ENNReal.coe_inv_two] <;>
    congr 1 <;>
    apply NNReal.eq <;>
    norm_num [unitInterval.coe_toNNReal,bernoulliRawSigmaHalf,unitInterval.symm]

/-- The precise law-only reading boundary, on one actual probability space.
Both real observations have the same nondegenerate Bernoulli law and agree
AE, but their raw sigma-algebras differ. The raw-valued reading stays valid. -/
theorem sourceBernoulli_lawOnly_rawSigma_reading_boundary :
    HasLaw bernoulliRawSigmaLawObservation (bernoulliMeasure (0:ℝ) 1 bernoulliRawSigmaHalf)
      bernoulliRawSigmaProbability ∧
    HasLaw bernoulliRawSigmaIndicator (bernoulliMeasure (0:ℝ) 1 bernoulliRawSigmaHalf)
      bernoulliRawSigmaProbability ∧
    bernoulliRawSigmaLawObservation =ᵐ[bernoulliRawSigmaProbability] bernoulliRawSigmaIndicator ∧
    MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance ≠
      MeasurableSpace.comap bernoulliRawSigmaIndicator inferInstance ∧
    MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance ≠
      MeasurableSpace.generateFrom {bernoulliRawSigmaLawObservation ⁻¹' ({1}:Set ℝ)} ∧
    bernoulliRawSigmaProbability {ω | bernoulliRawSigmaLawObservation ω=0}=(1:ℝ≥0∞)/2 ∧
    bernoulliRawSigmaProbability {ω | bernoulliRawSigmaLawObservation ω=1}=(1:ℝ≥0∞)/2 :=
  ⟨bernoulliRawSigmaLawObservation_hasLaw,bernoulliRawSigmaIndicator_hasLaw,
   bernoulliRawSigma_coupled_ae,bernoulliRawSigma_comap_ne,bernoulliRawSigma_not_single_generator,
   bernoulliRawSigma_nondegenerate⟩

end ProSto.Conditioning
