import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! The three-way decomposition stated in ch-rappels.tex:30–39. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

def finiteBorelAtoms (μ : Measure ℝ) : Set ℝ := {x | 0<μ {x}}

theorem finiteBorelAtoms_countable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (finiteBorelAtoms μ).Countable := by
  apply Measure.countable_meas_pos_of_disjoint_iUnion (fun x => measurableSet_singleton x)
  intro x y hxy
  exact disjoint_singleton.mpr hxy

theorem finiteBorelAtoms_remainder_no_atoms (μ : Measure ℝ) (x : ℝ) :
    μ.restrict (finiteBorelAtoms μ)ᶜ {x}=0 := by
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ finiteBorelAtoms μ
  · have hi : ({x}:Set ℝ) ∩ (finiteBorelAtoms μ)ᶜ = ∅ := by
      ext y
      simp only [mem_inter_iff,mem_singleton_iff,mem_compl_iff,mem_empty_iff_false,
        iff_false,not_and]
      intro h
      simpa [h] using hx
    rw [hi,measure_empty]
  · have hz : μ {x}=0 := le_antisymm (le_of_not_gt hx) bot_le
    exact measure_mono_null inter_subset_left hz

theorem finiteBorelAtoms_atomic_expansion (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.restrict (finiteBorelAtoms μ) = Measure.sum
      (fun a : finiteBorelAtoms μ => μ {a.val} • Measure.dirac a.val) := by
  let A := finiteBorelAtoms μ
  letI : Countable A := (finiteBorelAtoms_countable μ).to_subtype
  have hA : (⋃ a : A, ({a.val}:Set ℝ))=A := by ext x; simp
  change μ.restrict A = _
  calc
    μ.restrict A = μ.restrict (⋃ a : A, ({a.val}:Set ℝ)) := congrArg μ.restrict hA.symm
    _ = Measure.sum (fun a : A => μ.restrict {a.val}) :=
      Measure.restrict_iUnion (fun a b hab => disjoint_singleton.mpr
        (fun h => hab (Subtype.ext h))) (fun _ => measurableSet_singleton _)
    _ = _ := by
      simp_rw [Measure.restrict_singleton]
      rfl

theorem finiteBorel_three_part_decomposition (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ (f : ℝ → ℝ≥0∞) (σ δ : Measure ℝ) (A : Set ℝ),
      Measurable f ∧
      μ = volume.withDensity f + σ + δ ∧
      IsFiniteMeasure (volume.withDensity f) ∧ IsFiniteMeasure σ ∧ IsFiniteMeasure δ ∧
      volume.withDensity f ≪ volume ∧
      σ ⟂ₘ volume ∧
      (∀ x : ℝ, σ {x}=0) ∧
      A.Countable ∧ δ Aᶜ=0 ∧
      δ = Measure.sum (fun a : A => (μ.singularPart volume) {a.val} • Measure.dirac a.val) := by
  let S := μ.singularPart volume
  let A := finiteBorelAtoms S
  have hA := finiteBorelAtoms_countable S
  have hs := Measure.haveLebesgueDecomposition_spec μ volume
  refine ⟨μ.rnDeriv volume,S.restrict Aᶜ,S.restrict A,A,hs.1,?_,
    inferInstance,inferInstance,inferInstance,
    withDensity_absolutelyContinuous _ _,?_,?_,hA,?_,?_⟩
  · calc
      μ = volume.withDensity (μ.rnDeriv volume) + S := hs.2.2.trans (add_comm _ _)
      _ = _ := by rw [add_assoc,Measure.restrict_compl_add_restrict hA.measurableSet]
  · exact (Measure.mutuallySingular_singularPart μ volume).mono Measure.restrict_le_self le_rfl
  · exact finiteBorelAtoms_remainder_no_atoms S
  · rw [Measure.restrict_apply hA.measurableSet.compl]
    change S (Aᶜ ∩ A)=0
    rw [Set.compl_inter_self,measure_empty]
  · exact finiteBorelAtoms_atomic_expansion S

end ProSto.Basics
