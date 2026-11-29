import ProSto.Basics.IidRealLILVisibleAuxiliary
import Mathlib.Probability.Independence.InfinitePi

/-! Finite histories of the actual independent interval array. Each fresh
coordinate is independent of the entire preceding history, derived from
the product probability rather than a target embedded-step contract.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILAuxiliaryPrefix {A : Type*} (n : ℕ) (x : ℕ → A) : Fin n → A := fun i => x i

theorem iidRealLILAuxiliaryPrefix_measurable {A : Type*} [MeasurableSpace A] (n : ℕ) :
    Measurable (iidRealLILAuxiliaryPrefix (A := A) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def iidRealLILPrefixFiltration {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × (ℕ → A))) :=
  iidRealLILVisibleAuxiliaryFiltration B hm (iidRealLILAuxiliaryPrefix n)
    (iidRealLILAuxiliaryPrefix_measurable n)

theorem iidRealLILPrefixFiltration_mono {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) {n m : ℕ} (hnm : n ≤ m) (t : ℝ≥0) :
    iidRealLILPrefixFiltration (A := A) B hm n t ≤ iidRealLILPrefixFiltration B hm m t := by
  exact iidRealLILVisibleAuxiliaryFiltration_mono B hm
    (iidRealLILAuxiliaryPrefix (A := A) n) (iidRealLILAuxiliaryPrefix_measurable n)
    (iidRealLILAuxiliaryPrefix (A := A) m) (iidRealLILAuxiliaryPrefix_measurable m)
    (fun f : Fin m → A => fun i : Fin n => f (Fin.castLE hnm i))
    (Measurable.of_eval fun _ => measurable_pi_apply _) (fun _ => rfl) t

theorem iidRealLILPrefixFiltration_coordinate {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (n : ℕ) (i : Fin n) (t : ℝ≥0) :
    Measurable[iidRealLILPrefixFiltration (A := A) B hm n t]
      (fun z : Ω × (ℕ → A) => z.2 i) := by
  have hh := iidRealLILVisibleAuxiliaryFiltration_auxiliary B hm
    (iidRealLILAuxiliaryPrefix (A := A) n) (iidRealLILAuxiliaryPrefix_measurable n) t
  exact (measurable_pi_apply i).comp hh

theorem iidRealLIL_fresh_coordinate_independent_prefix {A : Type*} [MeasurableSpace A]
    (G : Measure A) [IsProbabilityMeasure G] (n : ℕ) :
    IndepFun (fun x : ℕ → A => x n) (iidRealLILAuxiliaryPrefix n)
      (Measure.infinitePi (fun _ : ℕ => G)) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => G)
    (X := fun (_ : ℕ) (a : A) => a) (fun _ => measurable_id)
  have hd : Disjoint ({n} : Finset ℕ) (Finset.range n) := by simp
  have hh := hi.indepFun_finset {n} (Finset.range n) hd (fun i => measurable_pi_apply i)
  have hf : Measurable (fun f : ({n} : Finset ℕ) → A => f ⟨n, by simp⟩) := measurable_pi_apply _
  have hg : Measurable (fun f : Finset.range n → A => fun i : Fin n =>
      f ⟨i, by simpa using i.isLt⟩) := Measurable.of_eval fun _ => measurable_pi_apply _
  exact hh.comp hf hg

end ProSto.Basics
