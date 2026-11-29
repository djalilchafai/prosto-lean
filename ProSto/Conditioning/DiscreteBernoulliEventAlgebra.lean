import ProSto.Conditioning.DiscreteCompletedAtomEventAlgebra
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! Bernoulli four-set algebra, ch-conditionnement.tex231–232. The raw
indicator observation is explicit; no upgrade from an AE-only binary law to
raw binary range is made. Empty/universal events and empty Ω are included. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Conditioning

def sourceBernoulliObservation {Ω : Type*} (B : Set Ω) : Ω → ℝ := B.indicator (fun _ => 1)

theorem sourceBernoulliObservation_comap {Ω : Type*} (B : Set Ω) :
    MeasurableSpace.comap (sourceBernoulliObservation B) inferInstance =
      MeasurableSpace.generateFrom {B} := by
  apply le_antisymm
  · exact MeasurableSpace.comap_indicator_const_le_generateFrom_singleton B (1 : ℝ)
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    have hAB : A=B := Set.mem_singleton_iff.mp hA
    subst A
    have he : sourceBernoulliObservation B ⁻¹' {1}=B := by
      ext ω
      by_cases hω : ω ∈ B <;> simp [sourceBernoulliObservation,hω]
    have hm : MeasurableSet[MeasurableSpace.comap (sourceBernoulliObservation B) inferInstance]
        (sourceBernoulliObservation B ⁻¹' {1}) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨{1},measurableSet_singleton 1,rfl⟩
    simpa only [he] using hm

theorem sourceBernoulli_measurable_event_iff {Ω : Type*} (B A : Set Ω) :
    MeasurableSet[MeasurableSpace.comap (sourceBernoulliObservation B) inferInstance] A ↔
      A=∅ ∨ A=B ∨ A=Bᶜ ∨ A=Set.univ := by
  rw [sourceBernoulliObservation_comap]
  exact measurableSet_generateFrom_singleton_iff

theorem sourceBernoulli_four_set_algebra {Ω : Type*} (B : Set Ω) :
    {A : Set Ω | MeasurableSet[MeasurableSpace.generateFrom {B}] A} =
      {∅,B,Bᶜ,Set.univ} := by
  ext A
  simp only [mem_ofPred_eq,measurableSet_generateFrom_singleton_iff,
    Set.mem_insert_iff,Set.mem_singleton_iff]

theorem sourceBernoulli_pair_generates {Ω : Type*} (B : Set Ω) :
    MeasurableSpace.generateFrom ({B,Bᶜ} : Set (Set Ω)) =
      MeasurableSpace.generateFrom {B} := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    rcases Set.mem_insert_iff.mp hA with h|h
    · subst A
      exact MeasurableSpace.measurableSet_generateFrom (by simp)
    · have hAB := Set.mem_singleton_iff.mp h
      subst A
      exact (MeasurableSpace.measurableSet_generateFrom (show B ∈ ({B} : Set (Set Ω)) by simp)).compl
  · apply MeasurableSpace.generateFrom_mono
    intro A hA
    simp only [Set.mem_singleton_iff] at hA
    simp [hA]

/-- The generated algebra conclusion also holds for every RAW binary-valued
real observation, with no probability assumption or choice of versions. -/
theorem sourceBinaryObservation_comap {Ω : Type*} (Y : Ω → ℝ)
    (hY : ∀ ω, Y ω=0 ∨ Y ω=1) :
    MeasurableSpace.comap Y inferInstance = MeasurableSpace.generateFrom {Y ⁻¹' {1}} := by
  have he : Y=sourceBernoulliObservation (Y ⁻¹' {1}) := by
    funext ω
    rcases hY ω with h|h <;> simp [sourceBernoulliObservation,Set.indicator,h]
  calc
    _ = MeasurableSpace.comap (sourceBernoulliObservation (Y ⁻¹' {1})) inferInstance :=
      congrArg (fun f : Ω → ℝ => MeasurableSpace.comap f inferInstance) he
    _ = _ := sourceBernoulliObservation_comap _

end ProSto.Conditioning
