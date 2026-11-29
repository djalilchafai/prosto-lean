import ProSto.Markov.SourceStochasticKernelOperations

/-! The algebra of stochastic kernels and the action of permutation
matrices on their entries, `ch-markov.tex` lines 404–412. -/

namespace ProSto.Markov

variable {E : Type*} [DecidableEq E]

/-- The deterministic transition x ↦ f x; for a permutation, its matrix
has its single 1 in row x at column f x. -/
def sourceMapTransition (f : E → E) (x y : E) : ℝ := if y = f x then 1 else 0

theorem sourceMapTransition_stochastic (f : E → E) :
    sourceMapTransition f ∈ transitionMLERealKernels E := by
  refine ⟨fun x y => ?_, fun x => hasSum_ite_eq (f x) (1 : ℝ)⟩
  dsimp [sourceMapTransition]
  split <;> norm_num

private theorem map_left (f : E → E) (K : E → E → ℝ) (x y : E) :
    realKernelComp (sourceMapTransition f) K x y = K (f x) y := by
  simp [realKernelComp, sourceMapTransition, ite_mul]

private theorem perm_right (p : Equiv.Perm E) (K : E → E → ℝ) (x y : E) :
    realKernelComp K (sourceMapTransition p) x y = K x (p.symm y) := by
  have he (z : E) : y = p z ↔ z = p.symm y := by simp [eq_comm, Equiv.eq_symm_apply]
  simp [realKernelComp, sourceMapTransition, he, mul_ite]

omit [DecidableEq E] in
private theorem stochastic_assoc {P Q R : E → E → ℝ}
    (hP : P ∈ transitionMLERealKernels E) (hQ : Q ∈ transitionMLERealKernels E)
    (hR : R ∈ transitionMLERealKernels E) :
    realKernelComp (realKernelComp P Q) R = realKernelComp P (realKernelComp Q R) := by
  funext x y
  have hb (z : E) : |R z y| ≤ 1 := by
    rw [abs_of_nonneg (hR.1 z y), ← (hR.2 z).tsum_eq]
    exact (hR.2 z).summable.le_tsum y (fun w _ => hR.1 z w)
  exact sourceKernelLawAction_pairing Q (P x) hQ.1 hQ.2 (hP.2 x) (hP.1 x) (fun z => R z y) hb

/-- Convexity, closure under multiplication, associativity and the two-sided
identity for the same set of real stochastic kernels. -/
theorem source_kernel_unital_semigroup :
    Convex ℝ (transitionMLERealKernels E) ∧
    sourceMapTransition (id : E → E) ∈ transitionMLERealKernels E ∧
    (∀ P ∈ transitionMLERealKernels E, ∀ Q ∈ transitionMLERealKernels E,
      realKernelComp P Q ∈ transitionMLERealKernels E) ∧
    (∀ P ∈ transitionMLERealKernels E, ∀ Q ∈ transitionMLERealKernels E,
      ∀ R ∈ transitionMLERealKernels E,
      realKernelComp (realKernelComp P Q) R = realKernelComp P (realKernelComp Q R)) ∧
    ∀ P : E → E → ℝ, realKernelComp (sourceMapTransition id) P = P ∧
      realKernelComp P (sourceMapTransition id) = P := by
  refine ⟨transitionMLERealKernels_convex E, sourceMapTransition_stochastic id,
    fun _ hP _ hQ => (source_kernel_composition_stochastic hP hQ).2,
    fun _ hP _ hQ _ hR => stochastic_assoc hP hQ hR, ?_⟩
  intro P
  exact ⟨funext₂ (map_left id P), funext₂ (perm_right (Equiv.refl E) P)⟩

/-- There exist noncommuting stochastic kernels precisely when the state
space contains two distinct states. The two constant resets witness it. -/
theorem source_kernels_noncommuting_iff :
    (∃ P ∈ transitionMLERealKernels E, ∃ Q ∈ transitionMLERealKernels E,
      realKernelComp P Q ≠ realKernelComp Q P) ↔ Nontrivial E := by
  constructor
  · rintro ⟨P, _, Q, _, h⟩
    by_contra! hs
    let : Subsingleton E := hs
    apply h
    funext x y
    have ht (f : E → ℝ) : (∑' z, f z) = f x := by
      apply tsum_eq_single x
      exact fun z hz => (hz (Subsingleton.elim z x)).elim
    simp only [realKernelComp, ht, Subsingleton.elim y x, mul_comm]
  · rintro ⟨x, y, hxy⟩
    let P := sourceMapTransition (fun _ : E => x)
    let Q := sourceMapTransition (fun _ : E => y)
    refine ⟨P, sourceMapTransition_stochastic _, Q, sourceMapTransition_stochastic _, ?_⟩
    intro he
    have h := congrFun (congrFun he x) y
    simp [P, Q, map_left, sourceMapTransition, Ne.symm hxy] at h

/-- The deterministic matrices of permutations form a group in the kernel
semigroup. Matrix order acts on the right: applying p then q represents pq. -/
theorem source_permutation_kernel_group :
    Function.Injective (fun p : Equiv.Perm E => sourceMapTransition p) ∧
    (∀ p : Equiv.Perm E, sourceMapTransition p ∈ transitionMLERealKernels E) ∧
    (∀ p q : Equiv.Perm E,
      realKernelComp (sourceMapTransition p) (sourceMapTransition q) = sourceMapTransition (p.trans q)) ∧
    ∀ p : Equiv.Perm E,
      realKernelComp (sourceMapTransition p) (sourceMapTransition p.symm) = sourceMapTransition id ∧
      realKernelComp (sourceMapTransition p.symm) (sourceMapTransition p) = sourceMapTransition id := by
  have hcomp (p q : Equiv.Perm E) :
      realKernelComp (sourceMapTransition p) (sourceMapTransition q) = sourceMapTransition (p.trans q) :=
    funext₂ (map_left p (sourceMapTransition q))
  refine ⟨?_, fun p => sourceMapTransition_stochastic p, hcomp, ?_⟩
  · intro p q he
    ext x
    have hx := congrFun (congrFun he x) (p x)
    by_contra hp
    simp [sourceMapTransition, hp] at hx
  · intro p
    simp [hcomp]

/-- Left, right and conjugate actions, with their exact row/column indices.
Both independent index permutations preserve the stochastic kernel domain. -/
theorem source_permutation_kernel_actions (K : E → E → ℝ) (p q : Equiv.Perm E) :
    (∀ x y, realKernelComp (sourceMapTransition p) K x y = K (p x) y) ∧
    (∀ x y, realKernelComp K (sourceMapTransition q) x y = K x (q.symm y)) ∧
    (∀ x y, realKernelComp (realKernelComp (sourceMapTransition p) K) (sourceMapTransition p.symm) x y =
      K (p x) (p y)) ∧
    (K ∈ transitionMLERealKernels E → (fun x y => K (p x) (q y)) ∈ transitionMLERealKernels E) := by
  refine ⟨map_left p K, perm_right q K, fun x y => ?_, fun hK => ?_⟩
  · rw [perm_right, map_left]
    rfl
  · have hp := (source_kernel_composition_stochastic (sourceMapTransition_stochastic p) hK).2
    have h := (source_kernel_composition_stochastic hp (sourceMapTransition_stochastic q.symm)).2
    have he : realKernelComp (realKernelComp (sourceMapTransition p) K) (sourceMapTransition q.symm) =
        (fun x y => K (p x) (q y)) := by
      funext x y
      rw [perm_right, map_left]
      rfl
    rwa [he] at h

end ProSto.Markov
