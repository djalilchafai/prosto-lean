import ProSto.Basics.StableLevyCountableProductTightness
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Actual zero-filled extensions of finite-coordinate probability laws.
Projectivity gives their finite projections eventually exactly, without
assuming existence of a countable process law. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyFiniteExtend (I : Finset ℕ) (x : I → ℝ) (k : ℕ) : ℝ :=
  if hk : k ∈ I then x ⟨k,hk⟩ else 0

theorem stableLevyFiniteExtend_continuous (I : Finset ℕ) : Continuous (stableLevyFiniteExtend I) := by
  apply continuous_pi
  intro k
  by_cases hk : k ∈ I
  · simp only [stableLevyFiniteExtend,dite_eq_left hk]
    exact continuous_apply (⟨k,hk⟩ : I)
  · simp only [stableLevyFiniteExtend,dite_eq_right hk]
    exact continuous_const

def stableLevyCountableFiniteExtension (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (n : ℕ) : ProbabilityMeasure (ℕ → ℝ) :=
  (P (Finset.range n)).map (stableLevyFiniteExtend (Finset.range n))

theorem stableLevyCountableFiniteExtension_projection
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (fun I => (P I : Measure (I → ℝ))))
    (I : Finset ℕ) (n : ℕ) (hI : I ⊆ Finset.range n) :
    (stableLevyCountableFiniteExtension P n : Measure (ℕ → ℝ)).map I.restrict =
      (P I : Measure (I → ℝ)) := by
  have hm : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
  change ((P (Finset.range n) : Measure ((Finset.range n) → ℝ)).map
    (stableLevyFiniteExtend (Finset.range n))).map I.restrict = _
  rw [Measure.map_map hm (stableLevyFiniteExtend_continuous _).measurable]
  have he : I.restrict ∘ stableLevyFiniteExtend (Finset.range n) =
      fun (x : Finset.range n → ℝ) (i : I) => x ⟨i.val,hI i.property⟩ := by
    funext x i
    simp only [Function.comp_def,Finset.restrict,stableLevyFiniteExtend,dite_eq_left (hI i.property)]
  rw [he]
  exact (hP (Finset.range n) I hI).symm

theorem stableLevyCountableFiniteExtension_projection_eventually
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (fun I => (P I : Measure (I → ℝ)))) (I : Finset ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (stableLevyCountableFiniteExtension P n : Measure (ℕ → ℝ)).map I.restrict =
        (P I : Measure (I → ℝ)) := by
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range I
  filter_upwards [eventually_ge_atTop N] with n hn
  exact stableLevyCountableFiniteExtension_projection P hP I n (hN.trans (Finset.range_mono hn))

theorem stableLevyCountableFiniteExtension_coordinate_zero
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ)) (n k : ℕ) (hk : k ∉ Finset.range n) :
    (stableLevyCountableFiniteExtension P n : Measure (ℕ → ℝ)).map (fun x => x k) =
      Measure.dirac 0 := by
  change ((P (Finset.range n) : Measure ((Finset.range n) → ℝ)).map
    (stableLevyFiniteExtend (Finset.range n))).map (fun x => x k) = _
  rw [Measure.map_map (measurable_pi_apply k) (stableLevyFiniteExtend_continuous _).measurable]
  have he : (fun x : ℕ → ℝ => x k) ∘ stableLevyFiniteExtend (Finset.range n) =
      fun _ => (0 : ℝ) := by
    funext x
    simp only [Function.comp_def,stableLevyFiniteExtend,dite_eq_right hk]
  rw [he,Measure.map_const,measure_univ,one_smul]

end ProSto.Basics
