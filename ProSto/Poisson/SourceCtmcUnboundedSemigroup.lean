import ProSto.Poisson.SourceCtmcUnboundedKernelIdentification

/-! Source endpoints for ch-poisson.tex lines 1889–1900 (section «semi-groupe et équations de
Kolmogorov»), for a countable state space and POSSIBLY UNBOUNDED rates, under the section's
standing assumption of non-explosion (a field of `SourceCtmcOriginalConstruction`).

`P_t(x,y) = ℙ(X_t = y | X_0 = x)` is the elementary conditional probability of the actual
chain; it is only defined (source and Lean alike) at states `x` charged by `ν = Loi(X_0)`.
We prove that at every such state it coincides with the explicit minimal kernel
`P̄_t = ∑_n P^{(n)}_t` built from the construction's own rates `λ` and jump kernel `P`
(`ctmcMinKernel C.rate C.chain.transition`), which is defined at every state; and that `P̄`
is a Markov semigroup: `P̄_0 = I`, `P̄_{t+s} = P̄_s P̄_t = P̄_t P̄_s` entrywise (countable sums
in `[0,∞]`, no summability side condition), rows of mass `≤ 1`, and `= 1` at charged states.
The Chapman–Kolmogorov identity is also stated for the actual kernel of `C` in the first
factor. No bound on `λ` is assumed anywhere. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]
open SourceCtmcOriginalConstruction

/-- ch-poisson.tex 1880–1882 and 1892: the actual transition kernel `P_t(x,y) = ℙ(X_t=y|X_0=x)`
equals the minimal kernel `P̄_t(x,y)` at every state charged by the initial law, for every `t`;
moreover the same `P̄` is the transition kernel of every other non-explosive construction `D`
(on any probability space, with any initial law) with the same rates and jump kernel, at every
state charged by `D`. No bound on the rates. -/
theorem source_ctmc_unbounded_transition_kernel_eq_minimal
    (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ (t : ℝ≥0) (x y : E), C.chain.initialLaw x ≠ 0 →
      C.transitionKernel t x y = ctmcMinKernel C.rate C.chain.transition t x y) ∧
    (∀ D : SourceCtmcOriginalConstruction Ω' E, D.rate = C.rate →
      D.chain.transition = C.chain.transition → ∀ (t : ℝ≥0) (x y : E),
        D.chain.initialLaw x ≠ 0 →
          D.transitionKernel t x y = ctmcMinKernel C.rate C.chain.transition t x y) := by
  refine ⟨fun t x y hx => ctmc_transitionKernel_eq_minKernel C t x y hx,
    fun D hr hK t x y hx => ?_⟩
  rw [ctmc_transitionKernel_eq_minKernel D t x y hx, hr, hK]

/-- ch-poisson.tex 1889–1890: `X_t ∼ νP_t`, i.e. for every `t`, `ℙ(X_t = y) = ∑_x ν(x)P_t(x,y)`
and `𝔼 f(X_t) = ∑_{x,y} ν(x)P_t(x,y)f(y)` for every `f ≥ 0`, with `P_t = P̄_t` the
(everywhere defined) transition kernel of the actual chain. No bound on the rates. -/
theorem source_ctmc_unbounded_marginal_law (C : SourceCtmcOriginalConstruction Ω E) (t : ℝ≥0) :
    (∀ y, C.chain.measure {ω | C.path ω t = y} =
      ∑' x, C.chain.initialLaw x * ctmcMinKernel C.rate C.chain.transition t x y) ∧
    C.chain.measure.map (fun ω => C.path ω t) =
      Measure.sum (fun y => (∑' x, C.chain.initialLaw x *
        ctmcMinKernel C.rate C.chain.transition t x y) • Measure.dirac y) ∧
    (∀ f : E → ℝ≥0∞, (∫⁻ ω, f (C.path ω t) ∂C.chain.measure) =
      ∑' x, ∑' y, C.chain.initialLaw x * ctmcMinKernel C.rate C.chain.transition t x y * f y) := by
  have hrow : ∀ x y, C.chain.initialLaw x * C.transitionKernel t x y =
      C.chain.initialLaw x * ctmcMinKernel C.rate C.chain.transition t x y := by
    intro x y
    by_cases hx : C.chain.initialLaw x = 0
    · simp [hx]
    · rw [ctmc_transitionKernel_eq_minKernel C t x y hx]
  obtain ⟨h1, h2, h3, -⟩ := source_ctmc_marginal_formula C t
  simp_rw [hrow] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- ch-poisson.tex 1892–1900 (`Propriété de Markov`, `semi-groupe de Markov`), for possibly
unbounded rates: with `P_t = P̄_t` (the transition kernel of the actual chain, see
`source_ctmc_unbounded_transition_kernel_eq_minimal`),
* `P_0 = I`;
* for all `x, y ∈ E` and `s, t ≥ 0`,
  `P_{t+s}(x,y) = ∑_z P_s(x,z)P_t(z,y) = ∑_z P_t(x,z)P_s(z,y)`
  (i.e. `P_{t+s} = P_s P_t = P_t P_s` as matrices);
* every row has mass `≤ 1`, and `= 1` at states charged by the initial law;
* the same identities hold with the actual conditional probabilities
  `ℙ(X_{t+s} = y | X_0 = x)` and `ℙ(X_s = z | X_0 = x)` of `C` at charged states `x`. -/
theorem source_ctmc_unbounded_markov_semigroup (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ x y, ctmcMinKernel C.rate C.chain.transition 0 x y = if x = y then 1 else 0) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x y,
      ctmcMinKernel C.rate C.chain.transition (t + s) x y =
        ∑' z, ctmcMinKernel C.rate C.chain.transition s x z *
          ctmcMinKernel C.rate C.chain.transition t z y ∧
      ctmcMinKernel C.rate C.chain.transition (t + s) x y =
        ∑' z, ctmcMinKernel C.rate C.chain.transition t x z *
          ctmcMinKernel C.rate C.chain.transition s z y) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, ∑' y, ctmcMinKernel C.rate C.chain.transition t x y ≤ 1) ∧
    (∀ (t : ℝ≥0) (x : E), C.chain.initialLaw x ≠ 0 →
      ∑' y, ctmcMinKernel C.rate C.chain.transition t x y = 1) ∧
    (∀ (s t : ℝ≥0) (x y : E), C.chain.initialLaw x ≠ 0 →
      C.transitionKernel (t + s) x y =
        ∑' z, C.transitionKernel s x z * ctmcMinKernel C.rate C.chain.transition t z y ∧
      C.transitionKernel (t + s) x y =
        ∑' z, C.transitionKernel t x z * ctmcMinKernel C.rate C.chain.transition s z y) := by
  have hK : ∀ x, ∑' y, C.chain.transition x y ≤ 1 := fun x => (C.chain.transition_row_sum x).le
  have hCK := fun {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : E) =>
    ctmcMinKernel_add C.rate C.chain.transition C.rate_pos hs ht x y
  refine ⟨ctmcMinKernel_zero _ _, fun s t hs ht x y => ⟨hCK hs ht x y, ?_⟩,
    fun t ht x => ctmcMinKernel_row_le_one _ _ C.rate_pos hK ht x,
    fun t x hx => ?_, fun s t x y hx => ⟨?_, ?_⟩⟩
  · rw [add_comm]; exact hCK ht hs x y
  · simp_rw [← ctmc_transitionKernel_eq_minKernel C t x _ hx]
    exact (source_ctmc_transition_kernel_basic C).2.2.1 t x hx
  · rw [ctmc_transitionKernel_eq_minKernel C _ x y hx]
    simp_rw [ctmc_transitionKernel_eq_minKernel C s x _ hx]
    push_cast
    exact hCK s.2 t.2 x y
  · rw [ctmc_transitionKernel_eq_minKernel C _ x y hx]
    simp_rw [ctmc_transitionKernel_eq_minKernel C t x _ hx]
    push_cast
    rw [add_comm]
    exact hCK t.2 s.2 x y

end ProSto.Poisson
