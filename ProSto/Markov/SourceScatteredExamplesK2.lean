import ProSto.Markov.SourceTwoStateTransitionMatrix
import ProSto.Markov.SourceKernelSemigroupPermutations
import ProSto.Markov.SourceConditionalIteratedTransition
import ProSto.Markov.SourceTransitionPathProducts
import ProSto.Markov.SourceMarginalSemigroup
import ProSto.Markov.SourceIntegerWalkRecurrence
import ProSto.Markov.SourceTransientInvariantConeDimensions
import ProSto.Markov.SourceMetropolisErgodicConsequences

/-! Scattered items of `ch-markov.tex`: the two-state chain (line 276),
kernel structure (lines 399–410), the iterated kernel (lines 306–323),
deterministic linear evolution of laws (lines 362–367), translation
invariance of the integer walk returns (lines 975–980), invariant cones of
transient kernels (lines 1886–1888) and the Metropolis–Hastings chain
(lines 3193–3194). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

/-! ### Two-state chain, lines 276–277 -/

/-- Line 276: for all switching probabilities p₀, p₁ in [0,1] there is a
transition kernel on the two states {0,1} with the displayed matrix, and every
transition kernel on two states is of this form (with p₀ = P(0,1), p₁ = P(1,0)). -/
theorem source_two_state_chain_kernel :
    (∀ p₀ p₁ : ℝ≥0∞, p₀ ≤ 1 → p₁ ≤ 1 → ∃ K : Kernel (Fin 2) (Fin 2), IsMarkovKernel K ∧
      ∀ i j, K i {j} = twoStateTransitionMatrix p₀ p₁ i j) ∧
    ∀ (K : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel K],
      (fun i j : Fin 2 => K i {j}) = twoStateTransitionMatrix (K 0 {1}) (K 1 {0}) :=
  ⟨fun p₀ p₁ h₀ h₁ => exists_twoState_transition_kernel p₀ p₁ h₀ h₁,
    fun K _ => twoState_transition_kernel_matrix K⟩

/-- Lines 276–277: identifying the two states with ℤ/2ℤ, the two-state matrix
is the matrix of a random walk on ℤ/2ℤ, i.e. P(x,y) = ρ(y − x) for a step law
ρ, if and only if p₀ = p₁. In that case the step law is ρ = (1−p)δ₀ + pδ₁. -/
theorem source_two_state_zmod_two_walk_iff (p₀ p₁ : ℝ≥0∞) :
    (∃ ρ : ZMod 2 → ℝ≥0∞, ∀ i j : ZMod 2, twoStateTransitionMatrix p₀ p₁ i j = ρ (j - i)) ↔
      p₀ = p₁ := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have h01 := hρ 0 1
    have h10 := hρ 1 0
    have e : ((0 : ZMod 2) - 1) = 1 - 0 := by decide
    rw [e] at h10
    exact (show p₀ = _ from h01).trans (show p₁ = _ from h10).symm
  · rintro rfl
    refine ⟨fun d => if d = 0 then 1 - p₀ else p₀, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> rfl

/-- The step law of the walk on ℤ/2ℤ is a probability vector when p ≤ 1. -/
theorem source_two_state_zmod_two_step_law (p : ℝ≥0∞) (hp : p ≤ 1) :
    (∑ d : ZMod 2, (if d = 0 then 1 - p else p)) = 1 := by
  change (∑ d : Fin 2, (if d = 0 then 1 - p else p)) = 1
  rw [Fin.sum_univ_two]
  simp [tsub_add_cancel_of_le hp]

/-! ### Structure of the set of kernels, lines 399–410 -/

variable {E : Type*} [DecidableEq E]

/-- Lines 399–402: convex combinations of stochastic kernels are stochastic,
and the set of stochastic kernels is convex. -/
theorem source_kernel_convexity :
    (∀ P ∈ transitionMLERealKernels E, ∀ Q ∈ transitionMLERealKernels E,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (fun x y => a * P x y + b * Q x y) ∈ transitionMLERealKernels E) ∧
    Convex ℝ (transitionMLERealKernels E) :=
  ⟨fun _ hP _ hQ a b ha hb hab => source_kernel_mixture_stochastic hP hQ a b ha hb hab,
    source_kernel_unital_semigroup.1⟩

/-- Lines 402–408: the product PQ (convergent sum over the intermediate
state) is stochastic; the set is a convex monoid with identity I(x,y)=1_{x=y};
it is non-abelian exactly when E has two distinct states (on a one-point
space the only kernel is I — a corrected qualification of the literal claim);
permutation matrices form a group inside it. -/
theorem source_kernel_composition_semigroup :
    (∀ P ∈ transitionMLERealKernels E, ∀ Q ∈ transitionMLERealKernels E,
      (∀ x y, HasSum (fun z => P x z * Q z y) (realKernelComp P Q x y)) ∧
      realKernelComp P Q ∈ transitionMLERealKernels E) ∧
    (Convex ℝ (transitionMLERealKernels E) ∧
      sourceMapTransition (id : E → E) ∈ transitionMLERealKernels E ∧
      (∀ P ∈ transitionMLERealKernels E, ∀ Q ∈ transitionMLERealKernels E,
        ∀ R ∈ transitionMLERealKernels E,
        realKernelComp (realKernelComp P Q) R = realKernelComp P (realKernelComp Q R)) ∧
      ∀ P : E → E → ℝ, realKernelComp (sourceMapTransition id) P = P ∧
        realKernelComp P (sourceMapTransition id) = P) ∧
    (sourceMapTransition (id : E → E) = fun x y => if x = y then 1 else 0) ∧
    ((∃ P ∈ transitionMLERealKernels E, ∃ Q ∈ transitionMLERealKernels E,
      realKernelComp P Q ≠ realKernelComp Q P) ↔ Nontrivial E) ∧
    (∀ p : Equiv.Perm E, sourceMapTransition p ∈ transitionMLERealKernels E) ∧
    (∀ p q : Equiv.Perm E,
      realKernelComp (sourceMapTransition p) (sourceMapTransition q) = sourceMapTransition (p.trans q)) ∧
    ∀ p : Equiv.Perm E,
      realKernelComp (sourceMapTransition p) (sourceMapTransition p.symm) = sourceMapTransition id ∧
      realKernelComp (sourceMapTransition p.symm) (sourceMapTransition p) = sourceMapTransition id := by
  obtain ⟨hc, hid, _, hassoc, hunit⟩ := source_kernel_unital_semigroup (E := E)
  obtain ⟨_, hmem, hmul, hinv⟩ := source_permutation_kernel_group (E := E)
  refine ⟨fun _ hP _ hQ => source_kernel_composition_stochastic hP hQ,
    ⟨hc, hid, hassoc, hunit⟩, ?_, source_kernels_noncommuting_iff, hmem, hmul, hinv⟩
  funext x y
  simp [sourceMapTransition, eq_comm]

/-- Lines 408–410: permutation matrices form a group in the kernel semigroup,
whose left, right and conjugation actions permute rows and/or columns and
preserve stochasticity. -/
theorem source_kernel_permutation_actions :
    Function.Injective (fun p : Equiv.Perm E => sourceMapTransition p) ∧
    (∀ p : Equiv.Perm E, sourceMapTransition p ∈ transitionMLERealKernels E) ∧
    (∀ p q : Equiv.Perm E,
      realKernelComp (sourceMapTransition p) (sourceMapTransition q) = sourceMapTransition (p.trans q)) ∧
    (∀ p : Equiv.Perm E,
      realKernelComp (sourceMapTransition p) (sourceMapTransition p.symm) = sourceMapTransition id ∧
      realKernelComp (sourceMapTransition p.symm) (sourceMapTransition p) = sourceMapTransition id) ∧
    ∀ (K : E → E → ℝ) (p q : Equiv.Perm E),
      (∀ x y, realKernelComp (sourceMapTransition p) K x y = K (p x) y) ∧
      (∀ x y, realKernelComp K (sourceMapTransition q) x y = K x (q.symm y)) ∧
      (∀ x y, realKernelComp (realKernelComp (sourceMapTransition p) K) (sourceMapTransition p.symm) x y =
        K (p x) (p y)) ∧
      (K ∈ transitionMLERealKernels E → (fun x y => K (p x) (q y)) ∈ transitionMLERealKernels E) :=
  ⟨source_permutation_kernel_group.1, source_permutation_kernel_group.2.1,
    source_permutation_kernel_group.2.2.1, source_permutation_kernel_group.2.2.2,
    fun K p q => source_permutation_kernel_actions K p q⟩

/-! ### Iterated kernel, lines 306–323 -/

section Iterated
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [Countable E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Lines 306–307 (with 309–311): for a chain CM(E,ν,P) and every n, the map
P_{0,n}(x,y) = P(X_n = y | X_0 = x) is a transition kernel with values in
[0,1]; at every state of positive initial mass it is the actual conditional
probability (its rows at null initial states are the rows of Pⁿ). -/
theorem source_iterated_transition_map (S : SourceMarkovProcess Ω E) (n : ℕ) :
    IsMarkovKernel (iteratedTransitionKernel S n) ∧
    (∀ x y, iteratedTransitionKernel S n x {y} ≤ 1) ∧
    (∀ x y, iteratedTransitionKernel S n x {y} = countableKernelPower S.transition n x y) ∧
    ∀ x y, S.initialLaw x ≠ 0 →
      S.measure[{ω | S.trajectory ω n = y} | {ω | S.trajectory ω 0 = x}] =
        iteratedTransitionKernel S n x {y} :=
  ⟨inferInstance, fun _ _ => prob_le_one, iteratedTransitionKernel_singleton S n,
    source_conditional_transition_singleton S n⟩

/-- Lines 322–323 ("par récurrence sur n, il vient"): the conclusion of the
induction, for every n ≥ 1 written as n = m+1: the conditional transition is
the sum over paths of products of one-step transitions, and equals
Σ_x P^{n−1}(x₀,x) P(x,xₙ). -/
theorem source_iterated_transition_by_induction (S : SourceMarkovProcess Ω E) (m : ℕ)
    (x y : E) (hx : S.initialLaw x ≠ 0) :
    S.measure[{ω | S.trajectory ω (m + 1) = y} | {ω | S.trajectory ω 0 = x}] =
      (∑' a : Fin m → E, ∏ i : Fin (m + 1),
        S.transition (pathWithEndpoints x y a i.castSucc) (pathWithEndpoints x y a i.succ)) ∧
    (∑' a : Fin m → E, ∏ i : Fin (m + 1),
        S.transition (pathWithEndpoints x y a i.castSucc) (pathWithEndpoints x y a i.succ)) =
      ∑' z, countableKernelPower S.transition m x z * S.transition z y :=
  conditional_transition_path_products S m x y hx

/-! ### Deterministic linear evolution of the laws, lines 362–367 -/

/-- Lines 362–367, laws: the instantaneous laws of any chain evolve by the
deterministic recursion ν_{n+1} = ν_n P given by the ℝ≥0∞-linear operator
ν ↦ νP on measures on E (no structure on E is used); it maps convex
combinations of laws to the same convex combinations, and laws to laws. -/
theorem source_law_evolution_deterministic_linear (S : SourceMarkovProcess Ω E)
    (ν : Measure E) (hν : ∀ x, S.initialLaw x = ν {x}) :
    let laws := fun n : ℕ => S.measure.map (fun ω => S.trajectory ω n)
    laws 0 = ν ∧ (∀ n, laws (n+1) = markovLawOperator S.transition 1 (laws n)) ∧
    (∀ η : ℕ → Measure E, η 0 = ν → (∀ n, η (n+1) = markovLawOperator S.transition 1 (η n)) →
      ∀ n, η n = laws n) ∧
    (∀ (a b : ℝ≥0∞) (μ₁ μ₂ : Measure E), markovLawOperator S.transition 1 (a • μ₁ + b • μ₂) =
      a • markovLawOperator S.transition 1 μ₁ + b • markovLawOperator S.transition 1 μ₂) ∧
    ∀ μ₁ : Measure E, IsProbabilityMeasure μ₁ →
      IsProbabilityMeasure (markovLawOperator S.transition 1 μ₁) := by
  intro laws
  obtain ⟨h0, -, hs, huniq⟩ := source_marginal_linear_recursion S ν hν
  refine ⟨h0, hs, huniq, fun a b μ₁ μ₂ => by simp, fun μ₁ h =>
    (markovLawOperator_semigroup S.transition S.transition_row_sum).2.2 1 μ₁ h⟩

end Iterated

/-- The fair coin kernel on two states: both transitions have mass 1/2. -/
def fairTwoStateKernel (_x _y : Fin 2) : ℝ≥0∞ := 2⁻¹

theorem fairTwoStateKernel_row_sum (x : Fin 2) : ∑' y, fairTwoStateKernel x y = 1 := by
  rw [tsum_fintype, Fin.sum_univ_two]
  simp [fairTwoStateKernel, ENNReal.inv_two_add_inv_two]

/-- Lines 362–364, trajectories: Markov trajectories are not deterministic in
general. For the fair two-state kernel such chains exist, and for every one
of them X₁ is not almost surely a function of X₀. -/
theorem source_trajectories_not_deterministic :
    (∃ S : SourceMarkovProcess (ℕ → Fin 2) (Fin 2), S.transition = fairTwoStateKernel) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω (Fin 2)),
      S.transition = fairTwoStateKernel →
      ¬ ∃ g : Fin 2 → Fin 2, ∀ᵐ ω ∂S.measure, S.trajectory ω 1 = g (S.trajectory ω 0) := by
  refine ⟨⟨finiteSetCanonicalSourceProcess fairTwoStateKernel fairTwoStateKernel_row_sum 0, rfl⟩, ?_⟩
  intro Ω _ S hS ⟨g, hg⟩
  have := S.probability
  obtain ⟨x, hx⟩ : ∃ x : Fin 2, S.measure {ω | S.trajectory ω 0 = x} ≠ 0 := by
    by_contra! h
    have hu : (Set.univ : Set Ω) = ⋃ x : Fin 2, {ω | S.trajectory ω 0 = x} := by
      ext ω; simp
    have := measure_univ (μ := S.measure)
    rw [hu] at this
    have h0 := measure_iUnion_null (μ := S.measure) h
    rw [h0] at this
    exact zero_ne_one this
  let a : Fin (0+1) → Fin 2 := fun _ => x
  have hA : {ω | ∀ i : Fin (0 + 1), S.trajectory ω i.val = a i} = {ω | S.trajectory ω 0 = x} := by
    ext ω; simp [a]
  have hc := S.markov_conditional 0 a (g x) (by rw [hA]; exact hx)
  have hB : {ω | (∀ i : Fin (0 + 1), S.trajectory ω i.val = a i) ∧ S.trajectory ω (0 + 1) = g x} =ᵐ[S.measure]
      {ω | ∀ i : Fin (0 + 1), S.trajectory ω i.val = a i} := by
    apply Filter.Eventually.set_eq
    filter_upwards [hg] with ω hω
    simp only [a, zero_add]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, by rw [hω, h ⟨0, by omega⟩]⟩
  rw [measure_congr hB, hS, hA, ENNReal.div_self hx (measure_ne_top _ _)] at hc
  simp only [fairTwoStateKernel] at hc
  have h2 : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  exact h2.ne' hc

/-! ### Simple walk on ℤ, lines 975–980 -/

private theorem symWalk_translate (n : ℕ) (x y k : ℤ) :
    countableKernelPower symmetricIntegerWalkKernel n (x + k) (y + k) =
      countableKernelPower symmetricIntegerWalkKernel n x y := by
  induction n generalizing y with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    change (∑' z, countableKernelPower symmetricIntegerWalkKernel n (x + k) z *
        symmetricIntegerWalkKernel z (y + k)) =
      ∑' z, countableKernelPower symmetricIntegerWalkKernel n x z * symmetricIntegerWalkKernel z y
    rw [← (Equiv.addRight k).tsum_eq]
    apply tsum_congr
    intro w
    simp only [Equiv.coe_addRight]
    rw [ih w]
    congr 1
    exact integerWalkStepKernel_toeplitz _ w y k

/-- The partial sums of independent fair ±1 steps have the law of the zero
row of the iterated transition matrix. -/
theorem symmetric_integer_walk_sum_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ε : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (ε i))
    (hi : iIndepFun ε P) (hl : ∀ i, HasLaw (ε i) (integerWalkStepKernel (2 : ℝ≥0∞)⁻¹ 0) P)
    (n : ℕ) (y : ℤ) :
    P {ω | ∑ i ∈ Finset.range n, ε i ω = y} = countableKernelPower symmetricIntegerWalkKernel n 0 y := by
  induction n generalizing y with
  | zero =>
    by_cases h : (0 : ℤ) = y
    · subst h; simp [countableKernelPower]
    · simp [countableKernelPower, h]
  | succ n ih =>
    let S : Ω → ℤ := fun ω => ∑ i ∈ Finset.range n, ε i ω
    have hS : Measurable S := Finset.measurable_sum _ (fun i _ => hm i)
    have hfun : (∑ j ∈ Finset.range n, ε j) = S := by
      funext ω; simp [S, Finset.sum_apply]
    have hind : IndepFun S (ε n) P := by
      have := hi.indepFun_finsetSum_of_notMem hm (s := Finset.range n) (i := n) (by simp)
      rwa [hfun] at this
    have hset : {ω | ∑ i ∈ Finset.range (n+1), ε i ω = y} =
        ⋃ z : ℤ, S ⁻¹' {z} ∩ ε n ⁻¹' {y - z} := by
      ext ω
      simp only [Finset.sum_range_succ, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, S]
      constructor
      · intro h; exact ⟨_, rfl, by omega⟩
      · rintro ⟨z, rfl, h⟩; omega
    have hdisj : Pairwise (Function.onFun Disjoint fun z : ℤ => S ⁻¹' {z} ∩ ε n ⁻¹' {y - z}) := by
      intro a b hab
      apply Set.disjoint_left.mpr
      intro ω ha hb
      exact hab (ha.1.symm.trans hb.1)
    rw [hset, measure_iUnion hdisj (fun z => (hS (measurableSet_singleton z)).inter
      ((hm n) (measurableSet_singleton _)))]
    change _ = ∑' z, countableKernelPower symmetricIntegerWalkKernel n 0 z * symmetricIntegerWalkKernel z y
    apply tsum_congr
    intro z
    rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _)]
    congr 1
    · exact ih z
    · rw [← Measure.map_apply (hm n) (measurableSet_singleton _), (hl n).map_eq]
      have := integerWalkStepKernel_toeplitz (2 : ℝ≥0∞)⁻¹ 0 (y - z) z
      simp only [zero_add, sub_add_cancel] at this
      exact this.symm

/-- Lines 975–977: for the simple walk on ℤ (fair ±1 steps ε_i, independent),
Pⁿ(x,x) = P(ε₁+⋯+εₙ = 0) = Pⁿ(0,0) for every state x and every n. -/
theorem source_integer_walk_diagonal_returns {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ε : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (ε i))
    (hi : iIndepFun ε P) (hl : ∀ i, HasLaw (ε i) (integerWalkStepKernel (2 : ℝ≥0∞)⁻¹ 0) P)
    (n : ℕ) (x : ℤ) :
    countableKernelPower symmetricIntegerWalkKernel n x x = P {ω | ∑ i ∈ Finset.range n, ε i ω = 0} ∧
    P {ω | ∑ i ∈ Finset.range n, ε i ω = 0} = countableKernelPower symmetricIntegerWalkKernel n 0 0 := by
  have ht : countableKernelPower symmetricIntegerWalkKernel n x x =
      countableKernelPower symmetricIntegerWalkKernel n 0 0 := by
    simpa using symWalk_translate n 0 0 x
  have hs := symmetric_integer_walk_sum_law P ε hm hi hl n 0
  exact ⟨ht.trans hs.symm, hs⟩

/-- Such fair-step models exist: the coordinates of the infinite product of
the step law. -/
theorem symmetric_integer_walk_steps_exist :
    let U := integerWalkStepKernel (2 : ℝ≥0∞)⁻¹ 0
    let := integerWalkStepKernel_isMarkov (2 : ℝ≥0∞)⁻¹ (ENNReal.inv_le_one.mpr (by norm_num))
    let P := Measure.infinitePi (fun _ : ℕ => U)
    IsProbabilityMeasure P ∧ (∀ i, Measurable (fun ω : ℕ → ℤ => ω i)) ∧
      iIndepFun (fun i (ω : ℕ → ℤ) => ω i) P ∧ ∀ i, HasLaw (fun ω : ℕ → ℤ => ω i) U P := by
  intro U _ P
  have hc (i : ℕ) : HasLaw (fun ω : ℕ → ℤ => ω i) U P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => U) i).hasLaw
  exact ⟨inferInstance, fun i => measurable_pi_apply i,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hc measurable_id.aemeasurable).mpr ⟨measurable_id.aemeasurable,
      Measure.map_id⟩, hc⟩

/-- Lines 978–980: G(x,x) = G(0,0) = Σₙ Pⁿ(0,0) for every x. -/
theorem source_integer_walk_green_diagonal (x : ℤ) :
    kernelGreenPotential symmetricIntegerWalkKernel x x =
      kernelGreenPotential symmetricIntegerWalkKernel 0 0 ∧
    kernelGreenPotential symmetricIntegerWalkKernel 0 0 =
      ∑' n : ℕ, countableKernelPower symmetricIntegerWalkKernel n 0 0 := by
  refine ⟨?_, rfl⟩
  unfold kernelGreenPotential
  apply tsum_congr
  intro n
  simpa using symWalk_translate n 0 0 x

/-! ### Invariant cones of transient kernels, lines 1886–1888 -/

/-- Lines 1886–1888: for irreducible transient kernels the set of invariant
measures can be empty, span dimension 1, or span dimension > 1 (here 2). -/
theorem source_transient_invariant_set_empty_one_or_more :
    (CanonicalKernelTransient dermanKernel dermanKernel_row_sum ∧
      (∀ x y, sourceKernelLeads dermanKernel x y) ∧ invariantSingletonVectors dermanKernel = ∅) ∧
    (CanonicalKernelTransient reflectedOutwardKernel reflectedOutwardKernel_row_sum ∧
      (∀ x y, sourceKernelLeads reflectedOutwardKernel x y) ∧
      Module.finrank ℝ (Submodule.span ℝ (invariantSingletonVectors reflectedOutwardKernel)) = 1) ∧
    (CanonicalKernelTransient biasedIntegerKernel biasedIntegerKernel_row_sum ∧
      (∀ x y, sourceKernelLeads biasedIntegerKernel x y) ∧
      1 < Module.finrank ℝ (Submodule.span ℝ (invariantSingletonVectors biasedIntegerKernel))) := by
  obtain ⟨h1, h2, h3a, h3b, h3c⟩ := transient_invariant_measure_cone_examples
  exact ⟨h1, h2, h3a, h3b, by rw [h3c]; norm_num⟩

/-! ### Metropolis–Hastings chain, lines 3193–3194 -/

section MH
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Lines 3193–3194 (with the hypotheses of lines 3198–3200 and 3227–3234:
μ charges every state, the proposal R has symmetric support and is
irreducible and aperiodic): the explicit Metropolis–Hastings kernel is a
stochastic kernel that is irreducible, recurrent with finite mean return
times (positive recurrent), aperiodic, and μ is reversible for it. -/
theorem source_metropolis_explicit_ergodic_reversible_chain
    (μ : E → ℝ) (R : E → E → ℝ) (hμ : ∀ x, 0 < μ x) (hμlaw : HasSum μ 1)
    (hR : ∀ x y, 0 ≤ R x y) (hrow : ∀ x, ∑' y, R x y = 1)
    (hsupp : ∀ x y, R x y = 0 ↔ R y x = 0)
    (hirr : RealKernelIrreducible R) (haper : ∀ x, sourceKernelPeriod R x = 1) :
    let P := mhHastingsEntry μ R
    (∀ x, HasSum (P x) 1 ∧ ∀ y, 0 ≤ P x y) ∧
    (∀ x y, μ x * P x y = μ y * P y x) ∧
    ∃ hK : ∀ x, ∑' y, realKernelENN P x y = 1,
      (∀ x y, sourceKernelLeads (realKernelENN P) x y) ∧
      CanonicalKernelRecurrent (realKernelENN P) hK ∧
      (∀ x, canonicalMeanReturnTime (realKernelENN P) hK x < ⊤) ∧
      ∀ x, sourceKernelPeriod P x = 1 := by
  intro P
  have hRs (x : E) : HasSum (R x) 1 := by
    have : Summable (R x) := by
      by_contra h
      have := hrow x
      rw [tsum_eq_zero_of_not_summable h] at this
      exact zero_ne_one this
    exact (hrow x) ▸ this.hasSum
  obtain ⟨hst, hdb, -, -, hirrP, haperP, -, -⟩ :=
    metropolisHastings_full_source_theorem μ R hμ hμlaw hR hRs hsupp
  have hnn (x y : E) : 0 ≤ P x y := (hst x).2 y
  have hProw (x : E) : ∑' y, P x y = 1 := (hst x).1.tsum_eq
  have hK (x : E) : ∑' y, realKernelENN P x y = 1 := by
    unfold realKernelENN
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn x) (hst x).1.summable, hProw x, ENNReal.ofReal_one]
  have hsum := (realKernelPower_bounds_and_convolution_summable P hnn hProw).2
  have leads (x y : E) : sourceKernelLeads (realKernelENN P) x y := by
    obtain ⟨n, hn, hp⟩ := hirrP hirr x y
    exact ⟨n, hn, (realKernelPower_pos_iff_countableKernelPower_pos P hnn hsum n x y).mp hp⟩
  let m : E → ℝ≥0∞ := fun x => ENNReal.ofReal (μ x)
  have bal : SourceDetailedBalance m (realKernelENN P) := by
    intro x y
    simp only [m, realKernelENN]
    rw [← ENNReal.ofReal_mul (hμ x).le, ← ENNReal.ofReal_mul (hμ y).le, hdb x y]
  have inv := source_reversible_implies_invariant m _ hK bal
  have hm : ∑' y, m y = 1 := by
    simp only [m]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (hμ x).le) hμlaw.summable, hμlaw.tsum_eq,
      ENNReal.ofReal_one]
  have pr := irreducible_invariantProbability_positiveRecurrent _ hK m inv hm leads
  exact ⟨hst, hdb, hK, leads, pr.1, fun x => (pr.2 x).1, haperP haper⟩

end MH

end ProSto.Markov
