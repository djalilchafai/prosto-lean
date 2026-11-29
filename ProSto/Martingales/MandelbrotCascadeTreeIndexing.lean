import ProSto.Martingales.MandelbrotCascadeBoundaryCountermodels
import Mathlib.Data.List.Basic

/-! Source147–154 and164–171: the complete finite-word binary tree and its
first two generations. False/true label the source's1/2; the erroneous empty
zeroth-power sentence has a separate accepted counterexample and correction. -/
open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeIndexLabel (b : Bool) : ℕ := if b then 2 else 1

theorem mandelbrotCascadeIndexLabel_injective :
    Function.Injective mandelbrotCascadeIndexLabel := by
  intro b c h
  cases b <;> cases c <;> simp_all [mandelbrotCascadeIndexLabel]

theorem mandelbrotCascadeIndexLabel_range :
    Set.range mandelbrotCascadeIndexLabel = {1,2} := by
  ext n
  constructor
  · rintro ⟨b,rfl⟩
    cases b <;> simp [mandelbrotCascadeIndexLabel]
  · intro hn
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem mandelbrotCascadeWordLevel_range (k : ℕ) :
    mandelbrotCascadeWordLevel k =
      Set.range (fun a : mandelbrotCascadeLevel k => List.ofFn a) := by
  ext v
  constructor
  · intro hv
    change v.length=k at hv
    subst k
    exact ⟨v.get,List.ofFn_get v⟩
  · rintro ⟨a,rfl⟩
    simp [mandelbrotCascadeWordLevel]

theorem mandelbrotCascade_all_word_levels :
    (⋃ k : ℕ, mandelbrotCascadeWordLevel k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  exact Set.mem_iUnion.mpr ⟨v.length,rfl⟩

theorem mandelbrotCascadeWordLevel_one :
    mandelbrotCascadeWordLevel 1 = {[false],[true]} := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hv
    cases b <;> simp
  · intro hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> rfl

theorem mandelbrotCascadeWordLevel_two :
    mandelbrotCascadeWordLevel 2 =
      {[false,false],[false,true],[true,false],[true,true]} := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp hv
    cases b <;> cases c <;> simp
  · intro hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl

theorem mandelbrotCascade_distinct_children (v : List Bool) :
    v++[false] ≠ v++[true] := by simp

theorem mandelbrotCascade_child_depth (v : List Bool) (b : Bool) :
    (v++[b]) ∈ mandelbrotCascadeWordLevel (v.length+1) := by
  simp [mandelbrotCascadeWordLevel]

/-- A genuine infinite original-space model satisfies every primitive weight
condition in the source. The root is a deterministic energy, not an extra factor. -/
theorem mandelbrotCascade_original_weight_model_exists :
    ∃ (W : List Bool → MandelbrotCascadeExponentialModel.Ω → ℝ),
      (∀ v, Measurable (W v)) ∧
      iIndepFun W MandelbrotCascadeExponentialModel.P ∧
      (∀ v w, IdentDistrib (W v) (W w)
        MandelbrotCascadeExponentialModel.P MandelbrotCascadeExponentialModel.P) ∧
      (∀ v, Integrable (W v) MandelbrotCascadeExponentialModel.P) ∧
      (∀ v, (∫ ω,W v ω ∂MandelbrotCascadeExponentialModel.P)=1) ∧
      (∀ v, ∀ᵐ ω ∂MandelbrotCascadeExponentialModel.P, 0<W v ω) ∧
      (∀ v r, ¬ (W v =ᵐ[MandelbrotCascadeExponentialModel.P] fun _ => r)) := by
  exact ⟨_,MandelbrotCascadeExponentialModel.weight_measurable,
    MandelbrotCascadeExponentialModel.weight_independent,
    MandelbrotCascadeExponentialModel.weight_identDistrib,
    MandelbrotCascadeExponentialModel.weight_integrable,
    MandelbrotCascadeExponentialModel.weight_mean,
    MandelbrotCascadeExponentialModel.weight_positive,
    MandelbrotCascadeExponentialModel.weight_nonconstant⟩

end ProSto.Martingales
