import ProSto.Poisson.SourceCtmcUnboundedKolmogorov
import ProSto.Poisson.SourceCtmcSynthesis
import ProSto.Poisson.SourceCtmcGeneratorDefinition

/-! ch-poisson.tex 1944–1950 (synthèse) : the three descriptions of the law of a
continuous-time Markov chain, by `(λ, P)`, by `Q` and by `(P_t)_{t ≥ 0}`, linked by
`∂_{t=0^+} P_t = Q = D_λ(P - I)`.

Model: the accepted original construction `SourceCtmcOriginalConstruction` (embedded chain with
kernel `P`, independent exponential clocks of rates `λ > 0` POSSIBLY UNBOUNDED, the section's
standing non-explosion). `P_t` is the transition kernel of the actual chain: at every state `x`
charged by `ν = Loi(X_0)` it is the conditional probability `ℙ(X_t = y | X_0 = x)`
(`SourceCtmcOriginalConstruction.transitionKernel`); at every state it is the minimal kernel
`P̄_t = ctmcMinKernel λ P t` (accepted, `source_ctmc_unbounded_transition_kernel_eq_minimal`),
which is the course's `P_t` under the chapter's null-event convention.

Proved here (no rate bound anywhere):
* `Q = D_λ(P - I)` and `Q = ∂_{t=0^+}P_t` (links);
* `Q` determines `(P_t)`: two constructions with the same generator have the same minimal
  kernel at every state and time (minimality of `P̄` among nonnegative solutions of the backward
  equation, applied in both directions), hence the same conditional probabilities at every state
  charged by both;
* `(P_t)` determines `Q` (uniqueness of the right derivative at `0`);
* each description, together with the initial law, determines the law of the trajectories. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

section Raw
variable {E : Type*} [Countable E]

/-- Raw form: the minimal kernel depends only on the generator `Q = D_λ(K - I)`, not on the
factorization `(λ, K)`. -/
theorem ctmc_minKernel_eq_of_sourceGenerator_eq (lam lam' : E → ℝ) (K K' : E → E → ℝ≥0∞)
    (hlam : ∀ x, 0 < lam x) (hlam' : ∀ x, 0 < lam' x)
    (hK : ∀ x, ∑' y, K x y ≤ 1) (hK' : ∀ x, ∑' y, K' x y ≤ 1)
    (hQ : sourceCtmcGenerator lam K = sourceCtmcGenerator lam' K') :
    ∀ t, 0 ≤ t → ∀ x y, ctmcMinKernel lam K t x y = ctmcMinKernel lam' K' t x y := by
  have hle : ∀ (l l' : E → ℝ) (L L' : E → E → ℝ≥0∞), (∀ x, 0 < l x) → (∀ x, 0 < l' x) →
      (∀ x, ∑' y, L x y ≤ 1) → (∀ x, ∑' y, L' x y ≤ 1) →
      sourceCtmcGenerator l L = sourceCtmcGenerator l' L' →
      ∀ t, 0 ≤ t → ∀ x y, ctmcMinReal l L t x y ≤ ctmcMinReal l' L' t x y := by
    intro l l' L L' hl hl' hL hL' hQ'
    refine ctmc_backward_minimal l L hl hL (ctmcMinReal l' L') (ctmcMinReal_zero l' L')
      (fun t _ x y => ENNReal.toReal_nonneg) fun t ht x y => ?_
    rw [hQ']
    exact ⟨(ctmc_backward_generator_sum l' L' hl' hL' ht x y).1,
      ctmc_backward_hasDerivWithinAt l' L' hl' hL' ht x y⟩
  intro t ht x y
  have h1 := hle lam lam' K K' hlam hlam' hK hK' hQ t ht x y
  have h2 := hle lam' lam K' K hlam' hlam hK' hK hQ.symm t ht x y
  exact (ENNReal.toReal_eq_toReal_iff' (ctmcMinKernel_ne_top lam K hlam hK ht x y)
    (ctmcMinKernel_ne_top lam' K' hlam' hK' ht x y)).mp (le_antisymm h1 h2)

end Raw

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]
open SourceCtmcOriginalConstruction

/-- ch-poisson.tex 1946, the links `∂_{t=0^+}P_t = Q = D_λ(P - I)`: for every `x, y`,
`Q(x,y) = ∑_z D_λ(x,z)(P(z,y) - 1_{z=y})` (countable matrix product, `D_λ ≥ 0` diagonal) and
`Q(x,y)` is the right derivative at `0` of `t ↦ P_t(x,y)`, `P_0 = I`. No rate bound. -/
theorem source_ctmc_three_descriptions_links (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ x y, 0 ≤ sourceGenRateDiagonal C x y) ∧
    (∀ x y, HasSum (fun z => sourceGenRateDiagonal C x z *
      (sourceGenKernelReal C z y - if z = y then 1 else 0)) (C.generator x y)) ∧
    (∀ x y, ctmcMinReal C.rate C.chain.transition 0 x y = if x = y then 1 else 0) ∧
    (∀ x y, HasDerivWithinAt (fun s => ctmcMinReal C.rate C.chain.transition s x y)
      (C.generator x y) (Ici 0) 0) ∧
    (∀ x y, Tendsto (fun t => (ctmcMinReal C.rate C.chain.transition t x y -
        ctmcMinReal C.rate C.chain.transition 0 x y) / t) (𝓝[>] 0) (𝓝 (C.generator x y))) := by
  obtain ⟨h1, h2⟩ := source_gen_generator_matrix_form C
  exact ⟨h1, h2, fun x y => (source_ctmc_unbounded_generator_right_derivative C x y).1,
    fun x y => (source_ctmc_unbounded_generator_right_derivative C x y).2.1,
    fun x y => (source_ctmc_unbounded_generator_right_derivative C x y).2.2⟩

/-- ch-poisson.tex 1944–1950, «`Q` détermine `(P_t)`»: two constructions (any probability
spaces, any initial laws) with the same generator have the same transition kernel: the same
minimal kernel at every state and time, and the same conditional probabilities
`ℙ(X_t = y | X_0 = x)` at every state charged by both initial laws. -/
theorem source_ctmc_generator_determines_semigroup (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E) (hQ : C.generator = D.generator) :
    (∀ t : ℝ, 0 ≤ t → ∀ x y, ctmcMinKernel C.rate C.chain.transition t x y =
      ctmcMinKernel D.rate D.chain.transition t x y) ∧
    (∀ (t : ℝ≥0) (x y : E), C.chain.initialLaw x ≠ 0 → D.chain.initialLaw x ≠ 0 →
      C.transitionKernel t x y = D.transitionKernel t x y) := by
  have hmin := ctmc_minKernel_eq_of_sourceGenerator_eq C.rate D.rate C.chain.transition
    D.chain.transition C.rate_pos D.rate_pos (fun x => (C.chain.transition_row_sum x).le)
    (fun x => (D.chain.transition_row_sum x).le) hQ
  refine ⟨hmin, fun t x y hC hD => ?_⟩
  rw [(source_ctmc_unbounded_transition_kernel_eq_minimal (Ω' := Ω) C).1 t x y hC,
    (source_ctmc_unbounded_transition_kernel_eq_minimal (Ω' := Ω') D).1 t x y hD]
  exact hmin t t.2 x y

/-- ch-poisson.tex 1944–1950, «`(P_t)` détermine `Q`»: if two constructions have the same
transition kernels `P_t` (at every state, for every `t ≥ 0`), they have the same generator,
since `Q = ∂_{t=0^+}P_t`. -/
theorem source_ctmc_semigroup_determines_generator (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E)
    (hP : ∀ t : ℝ, 0 ≤ t → ∀ x y, ctmcMinKernel C.rate C.chain.transition t x y =
      ctmcMinKernel D.rate D.chain.transition t x y) :
    C.generator = D.generator := by
  funext x y
  have hC := (source_ctmc_unbounded_generator_right_derivative C x y).2.2
  have hD := (source_ctmc_unbounded_generator_right_derivative D x y).2.2
  refine tendsto_nhds_unique hC (hD.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [ctmcMinReal]
  rw [hP t (le_of_lt ht) x y, hP 0 le_rfl x y]

/-- ch-poisson.tex 1950, «par la donnée de `(P_t)_{t ≥ 0}`»: the transition kernels `(P_t)` and
the initial law determine the law of the trajectories `(X_t)_{t ≥ 0}`. -/
theorem source_ctmc_law_by_semigroup (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E) (hν : C.chain.initialLaw = D.chain.initialLaw)
    (hP : ∀ t : ℝ, 0 ≤ t → ∀ x y, ctmcMinKernel C.rate C.chain.transition t x y =
      ctmcMinKernel D.rate D.chain.transition t x y) :
    C.chain.measure.map C.path = D.chain.measure.map D.path :=
  source_ctmc_law_by_generator C D hν (source_ctmc_semigroup_determines_generator C D hP)

/-- Same statement written only with the conditional probabilities
`P_t(x,y) = ℙ(X_t = y | X_0 = x)`, when the common initial law charges every state (so that
`P_t(x,·)` is defined for every `x`). -/
theorem source_ctmc_law_by_conditional_semigroup (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E) (hν : C.chain.initialLaw = D.chain.initialLaw)
    (hfull : ∀ x, C.chain.initialLaw x ≠ 0)
    (hP : ∀ (t : ℝ≥0) (x y : E), C.transitionKernel t x y = D.transitionKernel t x y) :
    C.generator = D.generator ∧ C.chain.measure.map C.path = D.chain.measure.map D.path := by
  have hmin : ∀ t : ℝ, 0 ≤ t → ∀ x y, ctmcMinKernel C.rate C.chain.transition t x y =
      ctmcMinKernel D.rate D.chain.transition t x y := by
    intro t ht x y
    have h := hP ⟨t, ht⟩ x y
    have h1 := (source_ctmc_unbounded_transition_kernel_eq_minimal (Ω' := Ω) C).1 ⟨t, ht⟩ x y (hfull x)
    have h2 := (source_ctmc_unbounded_transition_kernel_eq_minimal (Ω' := Ω') D).1 ⟨t, ht⟩ x y
      (hν ▸ hfull x)
    rw [h1, h2] at h
    exact h
  exact ⟨source_ctmc_semigroup_determines_generator C D hmin, source_ctmc_law_by_semigroup C D hν hmin⟩

end ProSto.Poisson
