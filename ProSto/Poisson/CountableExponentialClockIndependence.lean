import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Exponential

/-!
# Excluding one clock from an independent exponential family

Source: the independence and product-law setup implicit in the countable case
of `exp-compet`, `ch-poisson.tex`, lines 1853–1867. The remaining family is
indexed by the subtype of natural numbers different from the distinguished
index; this makes the exclusion explicit and avoids a hidden reindexing.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson

/-- From one mutually independent family, derive both the infinite-product
law of all clocks other than `z` and independence of that vector from clock
`z`. -/
theorem exponential_clock_exclusion_inputs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i))
    (hIndep : iIndepFun V P) (z : ℕ) :
    HasLaw (fun ω (j : {j : ℕ // j ≠ z}) => V j.1 ω)
      (Measure.infinitePi (fun j : {j : ℕ // j ≠ z} => expMeasure (rates j.1))) P ∧
    (V z) ⟂ᵢ[P] (fun ω (j : {j : ℕ // j ≠ z}) => V j.1 ω) := by
  let I : Type := {j : ℕ // j ≠ z}
  let W : Ω → I → ℝ := fun ω j => V j.1 ω
  let ratesOther : I → ℝ := fun j => rates j.1
  let lawsOther : I → Measure ℝ := fun j => expMeasure (ratesOther j)
  have hOtherIndep : iIndepFun (fun j : I => fun ω => V j.1 ω) P := by
    change iIndepFun (fun j : I => V j.1) P
    exact hIndep.precomp (f := V) Subtype.val_injective
  have hOtherLaw : HasLaw (fun (ω : Ω) (j : I) => V j.1 ω)
      (Measure.infinitePi lawsOther) P := by
    apply hOtherIndep.hasLaw_infinitePi
    · intro j
      exact hLaw j.1
    · exact (measurable_pi_iff.mpr fun (j : I) => hMeas j.1).aemeasurable
  have hFamilySpace : iIndep (fun i : ℕ => MeasurableSpace.comap (V i) inferInstance) P := by
    exact hIndep
  let otherIndices : Set ℕ := {i | i ≠ z}
  have hDisjoint : Disjoint ({z} : Set ℕ) otherIndices := by
    rw [Set.disjoint_left]
    intro i hi hz
    simp only [Set.mem_singleton_iff] at hi
    subst i
    exact hz rfl
  have hSpaceIndep :
      Indep (⨆ i ∈ ({z} : Set ℕ), MeasurableSpace.comap (V i) inferInstance)
        (⨆ i ∈ otherIndices, MeasurableSpace.comap (V i) inferInstance) P := by
    exact indep_iSup_of_disjoint
      (m := fun i : ℕ => MeasurableSpace.comap (V i) inferInstance)
      (_mΩ := (inferInstance : MeasurableSpace Ω))
      (fun i => measurable_iff_comap_le.mp (hMeas i)) hFamilySpace hDisjoint
  have hLeft :
      (⨆ i ∈ ({z} : Set ℕ), MeasurableSpace.comap (V i) inferInstance) =
        MeasurableSpace.comap (V z) inferInstance := by
    simp
  have hRight :
      (⨆ i ∈ otherIndices, MeasurableSpace.comap (V i) inferInstance) =
        MeasurableSpace.comap W inferInstance := by
    rw [MeasurableSpace.comap_process_pi]
    change (⨆ i : ℕ, ⨆ (_ : i ≠ z),
        MeasurableSpace.comap (V i) inferInstance) =
      (⨆ j : {j : ℕ // j ≠ z},
        MeasurableSpace.comap (V j.1) inferInstance)
    exact (iSup_subtype (p := fun i : ℕ => i ≠ z)
      (f := fun j : {i : ℕ // i ≠ z} =>
        MeasurableSpace.comap (V j.1) inferInstance)).symm
  have hFunIndep : (V z) ⟂ᵢ[P] W := by
    apply (IndepFun_iff_Indep (V z) W P).2
    rw [hLeft, hRight] at hSpaceIndep
    exact hSpaceIndep
  constructor
  · simpa [W, I, lawsOther, ratesOther] using hOtherLaw
  · simpa [W, I] using hFunIndep

end ProSto.Poisson
