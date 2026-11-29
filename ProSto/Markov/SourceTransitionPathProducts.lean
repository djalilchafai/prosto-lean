import ProSto.Markov.SourceConditionalIteratedTransition

/-! Original-chain kernel entries as products over the intermediate states,
and the two matrix products, `ch-markov.tex` lines 324–329. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

/-- Complete a word of interior states with the two stated endpoints. -/
def pathWithEndpoints {E : Type*} {n : ℕ} (x y : E) (a : Fin n → E) : Fin (n + 2) → E :=
  Fin.cons x (Fin.snoc a y)

private def interiorPathsEquiv {E : Type*} (n : ℕ) (x y : E) :
    (Fin n → E) ≃ sourceKernelEndpointPaths (n + 1) x y where
  toFun a := ⟨pathWithEndpoints x y a, rfl, by
    change Fin.snoc (α := fun _ => E) a y (Fin.last n) = y
    simp⟩
  invFun a i := a.val i.castSucc.succ
  left_inv a := by
    funext i
    simp [pathWithEndpoints]
  right_inv a := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact a.property.1.symm
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [pathWithEndpoints] using a.property.2.symm
      · simp [pathWithEndpoints]

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Countable E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- For each occupied start the actual endpoint conditional equals a sum over
exactly the interior states of successive transition products. The same path
sum is the right matrix recurrence obtained by exposing the last step. -/
theorem conditional_transition_path_products (S : SourceMarkovProcess Ω E) (n : ℕ)
    (x y : E) (hx : S.initialLaw x ≠ 0) :
    let pathSum := ∑' a : Fin n → E, ∏ i : Fin (n + 1),
      S.transition (pathWithEndpoints x y a i.castSucc) (pathWithEndpoints x y a i.succ)
    S.measure[{ω | S.trajectory ω (n + 1) = y} | {ω | S.trajectory ω 0 = x}] = pathSum ∧
    pathSum = ∑' z, countableKernelPower S.transition n x z * S.transition z y := by
  have hsum := sourceKernelPower_eq_endpoint_path_sum S.transition S.transition_row_sum (n + 1) x y
  rw [← (interiorPathsEquiv n x y).tsum_eq] at hsum
  exact ⟨(source_conditional_transition_singleton S (n + 1) x y hx).trans
    ((iteratedTransitionKernel_singleton S _ x y).trans hsum),
    hsum.symm.trans (sourceKernelPower_right_recurrence _ _ _ _)⟩

/-- The original nth transition matrix has both factorizations, including
rows where the initial law has zero mass. -/
theorem iteratedTransitionMatrix_products (S : SourceMarkovProcess Ω E) (n : ℕ) :
    (fun x y => iteratedTransitionKernel S (n + 1) x {y}) =
      countableKernelComp S.transition (countableKernelPower S.transition n) ∧
    countableKernelComp S.transition (countableKernelPower S.transition n) =
      countableKernelComp (countableKernelPower S.transition n) S.transition ∧
    countableKernelComp (countableKernelPower S.transition n) S.transition =
      countableKernelPower S.transition (n + 1) := by
  have hleft : countableKernelPower S.transition (n + 1) =
      countableKernelComp S.transition (countableKernelPower S.transition n) :=
    funext fun x => funext fun y => sourceKernelPower_left_recurrence _ n x y
  exact ⟨(funext fun x => funext fun y => iteratedTransitionKernel_singleton S _ x y).trans hleft,
    hleft.symm, rfl⟩

end ProSto.Markov
