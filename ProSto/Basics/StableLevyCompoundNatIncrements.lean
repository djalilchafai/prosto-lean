import ProSto.Basics.StableLevyCompoundPathIncrementLaws

/-! Countable grid independence follows from the actual finite increment
laws. No independence interface for the target process is assumed. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_iIndep_of_fin_prefix {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (X : ℕ → Ω → A)
    (h : ∀ n, iIndepFun (fun j : Fin n => X j.val) P) : iIndepFun X P := by
  apply iIndepFun_iff_finset.mpr
  intro s
  let N := s.sup id + 1
  let f : s → Fin N := fun j => ⟨j.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) j.property)⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact congrArg Fin.val he
  exact iIndepFun.precomp (g := f) hf (h N)

theorem stableLevyCompoundPath_nat_increments_independent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℕ → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun j : ℕ => fun ω : StableLevyCompoundPathSample =>
      stableLevyCompoundPath ω (t (j+1))-stableLevyCompoundPath ω (t j)) (stableLevyCompoundPathInput μ rate) := by
  apply stableLevy_iIndep_of_fin_prefix
  intro n
  exact stableLevyCompoundPath_increments_independent μ rate hr (fun j : Fin (n+1) => t j.val)
    (fun i j hij => ht hij)

end ProSto.Basics
