import ProSto.Poisson.SourceCtmcInvariantGenerator
import ProSto.Poisson.SourceCtmcCaracLTheorem
import ProSto.Markov.SourceDiscreteJumpGeneratorRows
import ProSto.Markov.SourceDiscreteJumpTimeRecursion
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.PeriodReturnKernelClosure
import ProSto.Markov.InvariantTransientDominatedLimit

/-! ch-poisson.tex 2005–2041, table `tab:discr-cont` («Tableau analogique entre chaînes de
Markov à temps discret et à temps continu»), row by row.

Discrete side: an original chain `S : SourceMarkovProcess Ω E` (initial law `ν`, kernel `P`);
`Pⁿ = countableKernelPower P n`; `L = P - I = greenGeneratorEntry P`; the jump times
`S_n = discretePathJumpTime` of the actual path. Continuous side: the accepted original
construction `C : SourceCtmcOriginalConstruction Ω E` (standing non-explosion,
`P(T_∞ = ∞) = 1`, rates possibly unbounded), `L = Q = C.generator`, `P_t` its transition kernel
(minimal kernel `P̄_t`, equal to `ℙ(X_t = y | X_0 = x)` at charged states), the actual jump times
`S_n = sourceGenJumpTime`. Conditioning on `{X_{S_n} = x}` (resp. `{S_n < ∞, X_{S_n} = x}`) is
the elementary conditional probability given an event of positive probability. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov SourceCtmcOriginalConstruction

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Rows 1–2: countable `E`, initial law `ν`; `X_0 ∼ ν` for the sequence and for the process. -/
theorem source_table_initial_law (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) :
    (∀ x, S.measure {ω | S.trajectory ω 0 = x} = S.initialLaw x) ∧
    (∀ x, C.chain.measure {ω | C.path ω 0 = x} = C.chain.initialLaw x) :=
  ⟨S.initial_atom, (source_ctmc_transition_kernel_basic C).2.1⟩

/-- Row 3: `Pⁿ(x,y) = ℙ(X_n = y | X_0 = x)` and `P_t(x,y) = ℙ(X_t = y | X_0 = x)` (at states
charged by `ν`, where the conditional probability is defined). -/
theorem source_table_transition_kernels (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) :
    (∀ n x y, S.initialLaw x ≠ 0 →
      S.measure {ω | S.trajectory ω 0 = x ∧ S.trajectory ω n = y} /
        S.measure {ω | S.trajectory ω 0 = x} = countableKernelPower S.transition n x y) ∧
    (∀ t x y, C.transitionKernel t x y = C.chain.measure[{ω | C.path ω t = y} | {ω | C.path ω 0 = x}]) ∧
    (∀ (t : ℝ≥0) x y, C.chain.initialLaw x ≠ 0 →
      C.transitionKernel t x y = ctmcMinKernel C.rate C.chain.transition t x y) :=
  ⟨fun n x y hx => sourceMarkovProcess_conditional_transition_power S n x y hx, fun _ _ _ => rfl,
    (source_ctmc_unbounded_transition_kernel_eq_minimal (Ω' := Ω) C).1⟩

/-- Row 4: the explosion time `T_∞ ∈ [0, +∞]` (an `ℝ≥0∞`-valued total clock); almost surely
the jump times increase to `T_∞`, and `T_∞ = ∞` a.s. under the standing assumption. -/
theorem source_table_explosion_time (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ᵐ ω ∂C.chain.measure, Monotone (fun n => sourceGenJumpTime C n ω) ∧
      Tendsto (fun n => sourceGenJumpTime C n ω) atTop (𝓝 (sourceGenExplosionTime C ω))) ∧
    (∀ᵐ ω ∂C.chain.measure, sourceGenExplosionTime C ω = ∞) :=
  ⟨source_carac_L_i C, (source_gen_defined_all_times C).1⟩

/-- Row 5: Markov semigroups `(Pⁿ)_{n ∈ ℕ}` and `(P_t)_{t ∈ ℝ_+}`: `P⁰ = I`, `P^{m+n} = P^m Pⁿ`,
stochastic rows; `P_0 = I`, `P_{t+s} = P_s P_t`, rows of mass `≤ 1` and `= 1` at charged states. -/
theorem source_table_semigroups (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) :
    (∀ x y, countableKernelPower S.transition 0 x y = if x = y then 1 else 0) ∧
    (∀ m n x y, countableKernelPower S.transition (m + n) x y =
      ∑' z, countableKernelPower S.transition m x z * countableKernelPower S.transition n z y) ∧
    (∀ n x, ∑' y, countableKernelPower S.transition n x y = 1) ∧
    (∀ x y, ctmcMinKernel C.rate C.chain.transition 0 x y = if x = y then 1 else 0) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x y, ctmcMinKernel C.rate C.chain.transition (t + s) x y =
      ∑' z, ctmcMinKernel C.rate C.chain.transition s x z *
        ctmcMinKernel C.rate C.chain.transition t z y) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, ∑' y, ctmcMinKernel C.rate C.chain.transition t x y ≤ 1) ∧
    (∀ (t : ℝ≥0) (x : E), C.chain.initialLaw x ≠ 0 →
      ∑' y, ctmcMinKernel C.rate C.chain.transition t x y = 1) := by
  obtain ⟨h0, hck, hle, hone, -⟩ := source_ctmc_unbounded_markov_semigroup C
  exact ⟨fun x y => rfl, fun m n x y => countableKernelPower_add _ m n x y,
    fun n x => countableKernelPower_row_sum _ S.transition_row_sum n x, h0,
    fun s t hs ht x y => (hck s t hs ht x y).1, hle, hone⟩

/-- Rows 6–8: the discrete generator `L = P - I` (rows summable with sum `0`); the continuous
generator `L = lim_{t → 0^+} (P_t - I)/t`, with its «écriture temporisée» `L = D_λ(P - I)`,
i.e. `Q = λ · (P - I)` entrywise. -/
theorem source_table_generators (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) :
    (∀ x y, greenGeneratorEntry S.transition x y =
      (S.transition x y).toReal - if x = y then 1 else 0) ∧
    (∀ x, HasSum (greenGeneratorEntry S.transition x) 0) ∧
    (∀ x y, Tendsto (fun t => (ctmcMinReal C.rate C.chain.transition t x y -
        ctmcMinReal C.rate C.chain.transition 0 x y) / t) (𝓝[>] 0) (𝓝 (C.generator x y))) ∧
    (∀ x y, ctmcMinReal C.rate C.chain.transition 0 x y = if x = y then 1 else 0) ∧
    (∀ x y, HasSum (fun z => sourceGenRateDiagonal C x z *
      (sourceGenKernelReal C z y - if z = y then 1 else 0)) (C.generator x y)) ∧
    (∀ x y, C.generator x y = C.rate x * greenGeneratorEntry C.chain.transition x y) := by
  classical
  obtain ⟨-, hD, h0, -, hlim⟩ := source_ctmc_three_descriptions_links C
  exact ⟨fun x y => rfl, fun x => (discrete_jump_generator_entries _ S.transition_row_sum x).2.2,
    hlim, h0, hD, fun x y => (source_gen_generator_discrete_generator C x y).2⟩

theorem lintegral_sourceMarkov_marginal (S : SourceMarkovProcess Ω E) (n : ℕ)
    (f : E → ℝ≥0∞) :
    ∫⁻ ω, f (S.trajectory ω n) ∂S.measure =
      ∑' x, ∑' y, S.initialLaw x * countableKernelPower S.transition n x y * f y := by
  have hX := sourceMarkovProcess_coordinate_measurable S n
  have hmap : ∀ y, S.measure.map (fun ω => S.trajectory ω n) {y} =
      ∑' x, S.initialLaw x * countableKernelPower S.transition n x y := fun y => by
    rw [Measure.map_apply hX (measurableSet_singleton y)]
    exact sourceMarkovProcess_marginal S n y
  rw [← lintegral_map (measurable_of_countable f) hX, lintegral_countable']
  simp_rw [hmap, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  ring

/-- Row 9: `𝔼 f(X_n) = νPⁿf` and `𝔼 f(X_t) = νP_t f`, for every `f ≥ 0` (sums in `[0,∞]`); for
bounded real `f` on the continuous side the family is summable and the identity holds. -/
theorem source_table_expectations (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) :
    (∀ n (f : E → ℝ≥0∞), ∫⁻ ω, f (S.trajectory ω n) ∂S.measure =
      ∑' x, ∑' y, S.initialLaw x * countableKernelPower S.transition n x y * f y) ∧
    (∀ (t : ℝ≥0) (f : E → ℝ≥0∞), ∫⁻ ω, f (C.path ω t) ∂C.chain.measure =
      ∑' x, ∑' y, C.chain.initialLaw x * ctmcMinKernel C.rate C.chain.transition t x y * f y) ∧
    (∀ (t : ℝ≥0) (f : E → ℝ), (∃ M, ∀ y, |f y| ≤ M) →
      Summable (fun p : E × E => (C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2).toReal * f p.2) ∧
      ∫ ω, f (C.path ω t) ∂C.chain.measure =
        ∑' p : E × E, (C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2).toReal * f p.2) :=
  ⟨lintegral_sourceMarkov_marginal S, fun t f => (source_ctmc_unbounded_marginal_law C t).2.2 f,
    fun t f hf => (source_ctmc_marginal_formula C t).2.2.2 f hf⟩

/-- Rows 11–12: jumps; `S_0 = 0`, `S_{n+1} = inf{k > S_n : X_k ≠ X_{S_n}}` and
`S_{n+1} = inf{t > S_n : X_t ≠ X_{S_n}}` (empty infimum `= ∞`; `∞` is then absorbing). -/
theorem source_table_jump_times (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) (ω : Ω) (ω' : Ω') :
    (discretePathJumpTime (S.trajectory ω) 0 = 0 ∧
      (∀ n u : ℕ, discretePathJumpTime (S.trajectory ω) n = ↑u →
        discretePathJumpTime (S.trajectory ω) (n+1) =
          ⨅ k : {k : ℕ // u < k ∧ S.trajectory ω k ≠ S.trajectory ω u}, (k.val : WithTop ℕ)) ∧
      (∀ n, discretePathJumpTime (S.trajectory ω) n = ⊤ →
        discretePathJumpTime (S.trajectory ω) (n+1) = ⊤)) ∧
    (sourceGenJumpTime C 0 ω' = 0 ∧
      (∀ n, sourceGenJumpTime C (n+1) ω' =
        ⨅ t : {t : ℝ≥0 | sourceGenJumpTime C n ω' < (t : ℝ≥0∞) ∧
          C.path ω' t ≠ C.path ω' (sourceGenJumpTime C n ω').toNNReal}, (t.val : ℝ≥0∞)) ∧
      (∀ n, {t : ℝ≥0 | sourceGenJumpTime C n ω' < (t : ℝ≥0∞) ∧
          C.path ω' t ≠ C.path ω' (sourceGenJumpTime C n ω').toNNReal} = ∅ →
        sourceGenJumpTime C (n+1) ω' = ∞)) :=
  ⟨discrete_jump_times_recursion _, source_gen_jump_times_definition C ω'⟩

theorem discrete_destination_atom_generator (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (x y : E) (hy : y ≠ x) (hx : K x x < 1) :
    K x y / (1 - K x x) =
      ENNReal.ofReal (-greenGeneratorEntry K x y / greenGeneratorEntry K x x) := by
  have hle : ∀ z, K x z ≤ 1 := fun z => by rw [← hK x]; exact ENNReal.le_tsum z
  have htop : ∀ z, K x z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.one_ne_top (hle z)
  have hxx : (K x x).toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal (htop x) ENNReal.one_ne_top).mpr hx
    simpa using this
  have hrw : -greenGeneratorEntry K x y / greenGeneratorEntry K x x =
      (K x y).toReal / (1 - (K x x).toReal) := by
    simp only [greenGeneratorEntry, Ne.symm hy, ite_false, ite_true, sub_zero]
    rw [neg_div, ← div_neg, neg_sub]
  rw [hrw, ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_toReal (htop y),
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal (htop x)]

/-- Rows 13–14 (discrete column): conditionally on `{X_{S_n} = x}` (positive probability), for
`L(x,x) ≠ 0`, the holding time `S_{n+1} - S_n` has law `Geo_{ℕ^*}(-L(x,x))`, independent of the next
state, whose law is `P(X_{S_{n+1}} = y | X_{S_n} = x) = -L(x,y)/L(x,x)` for `y ≠ x`; for `L(x,x) = 0`
the next jump time is `∞` with conditional probability one. -/
theorem source_table_discrete_jumps (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E)
    (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) :
    (greenGeneratorEntry S.transition x x ≠ 0 →
      (∃ p : unitInterval, (p : ℝ) = -greenGeneratorEntry S.transition x x ∧ 0 < (p : ℝ) ∧
        HasLaw (fun ω => (discreteJumpHolding S n ω, discreteJumpDestination S n ω))
          (((geometricMeasure p).map Nat.succ).prod (discreteGeneratorDestinationLaw S.transition x))
          (S.measure[|discreteJumpEndpoint S n x])) ∧
      ∀ y, y ≠ x → S.measure[{ω | discreteJumpDestination S n ω = y} | discreteJumpEndpoint S n x] =
        ENNReal.ofReal (-greenGeneratorEntry S.transition x y / greenGeneratorEntry S.transition x x)) ∧
    (greenGeneratorEntry S.transition x x = 0 →
      S.measure[{ω | discretePathJumpTime (S.trajectory ω) (n+1) = ⊤} | discreteJumpEndpoint S n x] = 1) := by
  have hle : S.transition x x ≤ 1 := by
    rw [← S.transition_row_sum x]; exact ENNReal.le_tsum x
  have htop : S.transition x x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hL : greenGeneratorEntry S.transition x x = (S.transition x x).toReal - 1 := by
    simp [greenGeneratorEntry]
  have hiff : greenGeneratorEntry S.transition x x = 0 ↔ S.transition x x = 1 := by
    rw [hL, sub_eq_zero]
    constructor
    · intro h; rw [← ENNReal.ofReal_toReal htop, h, ENNReal.ofReal_one]
    · intro h; rw [h, ENNReal.toReal_one]
  refine ⟨fun hne => ?_, fun h0 => (discrete_jump_absorbing_conditional S n x hp (hiff.mp h0)).2⟩
  have hlt : S.transition x x < 1 := lt_of_le_of_ne hle (fun h => hne (hiff.mpr h))
  refine ⟨discrete_jump_generator_pair_law S n x hp hlt, fun y hy => ?_⟩
  rw [(discrete_jump_marginal_atoms S n x hp hlt 1 one_pos y hy).2]
  exact discrete_destination_atom_generator _ S.transition_row_sum x y hy hlt

/-- Rows 13–14 (continuous column, theorem carac-L): conditionally on `{S_n < ∞, X_{S_n} = x}`
(positive probability), if `L(x,x) ≠ 0` then `S_{n+1} < ∞` a.s., `S_{n+1} - S_n ∼ Exp(-L(x,x))`,
independent of `X_{S_{n+1}}`, and `P(X_{S_{n+1}} = y) = -L(x,y)/L(x,x)` for `y ≠ x`; if
`L(x,x) = 0` then `S_{n+1} = ∞` a.s. -/
theorem source_table_continuous_jumps (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) :
    (C.generator x x ≠ 0 →
      (∀ᵐ ω ∂sourceGenConditioned C n x, sourceGenJumpTime C (n+1) ω ≠ ∞) ∧
      IndepFun (sourceCtmcActualHoldingDuration C.chain C.waits n)
        (sourceCtmcActualNextJumpState C.chain C.waits n) (sourceGenConditioned C n x) ∧
      HasLaw (sourceCtmcActualHoldingDuration C.chain C.waits n) (expMeasure (-C.generator x x))
        (sourceGenConditioned C n x) ∧
      ∀ y : E, y ≠ x → sourceGenConditioned C n x
        {ω | sourceCtmcActualNextJumpState C.chain C.waits n ω = y} =
          ENNReal.ofReal (-C.generator x y / C.generator x x)) ∧
    (C.generator x x = 0 → ∀ᵐ ω ∂sourceGenConditioned C n x, sourceGenJumpTime C (n+1) ω = ∞) := by
  refine ⟨fun hx => ?_, fun hx => source_carac_L_ii_a C n x hpos hx⟩
  obtain ⟨h1, h2⟩ := source_carac_L_ii_b_finite_independent C n x hpos hx
  obtain ⟨-, h3, h4⟩ := source_carac_L_ii_b_laws C n x hpos hx
  exact ⟨h1, h2, h3, h4⟩

/-- Row 15: `x` absorbant ssi `L(x,x) = 0`. Discrete: `{x}` closed ⟺ `P(x,x) = 1` ⟺ `L(x,x) = 0`.
Continuous: `Q(x,x) = 0` ⟺ `P(x,x) = 1`; once at such an `x` (at a jump time of positive
probability) the process stays at `x` forever a.s., while at `x` with `Q(x,x) ≠ 0` it leaves `x`
a.s. at the next (finite) jump time. -/
theorem source_table_absorbing (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) (x : E) :
    (sourceKernelClassClosed S.transition S.transition_row_sum {x} ↔
      greenGeneratorEntry S.transition x x = 0) ∧
    (C.generator x x = 0 ↔ C.chain.transition x x = 1) ∧
    (∀ n, C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0 → C.generator x x = 0 →
      ∀ᵐ ω ∂sourceGenConditioned C n x, ∀ t : ℝ≥0, sourceGenJumpTime C n ω ≤ (t : ℝ≥0∞) →
        C.path ω t = x) ∧
    (∀ n, C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0 → C.generator x x ≠ 0 →
      ∀ᵐ ω ∂sourceGenConditioned C n x, sourceGenJumpTime C (n+1) ω ≠ ∞ ∧
        C.path ω (sourceGenJumpTime C (n+1) ω).toNNReal ≠ x) := by
  have hle : S.transition x x ≤ 1 := by
    rw [← S.transition_row_sum x]; exact ENNReal.le_tsum x
  have htop : S.transition x x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  refine ⟨?_, sourceCtmcGenerator_diagonal_zero_iff C.rate C.rate_pos _ C.chain.transition_row_sum x,
    fun n hp hx => source_horcomp_absorbing_constant C n x hp hx,
    fun n hp hx => source_horcomp_nonabsorbing_jump C n x hp hx⟩
  rw [absorbingState_iff_diagonal_one]
  simp only [greenGeneratorEntry, ite_true, sub_eq_zero]
  constructor
  · intro h; rw [h, ENNReal.toReal_one]
  · intro h; rw [← ENNReal.ofReal_toReal htop, h, ENNReal.ofReal_one]

/-- Rows 16–17: invariance. Discrete: for `μ` with finite entries, `μP = μ ⟺ μL = 0` (`μL = 0`:
each signed series `∑_x μ(x)L(x,y)` summable with sum `0`). Continuous, under
`P(T_∞ = ∞) = 1` for the chain started from the states charged by `μ` (here: `μ` charges only states
charged by `ν`, e.g. `ν = μ/μ(E)`), for `μ` finite:
`(μP_t = μ ∀t ≥ 0) ⟺ μL = 0`; direction `⇒` holds for every `μ` with finite entries. -/
theorem source_table_invariance (S : SourceMarkovProcess Ω E)
    (C : SourceCtmcOriginalConstruction Ω' E) (μ : E → ℝ≥0) :
    ((∀ y, ∑' x, (μ x : ℝ≥0∞) * S.transition x y = μ y) ↔
      ∀ y, HasSum (fun x => (μ x : ℝ) * greenGeneratorEntry S.transition x y) 0) ∧
    ((∀ t : ℝ, 0 ≤ t → ∀ y,
      ∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y = μ y) →
      ∀ y, HasSum (fun x => (μ x : ℝ) * C.generator x y) 0) ∧
    (Summable (fun x => (μ x : ℝ)) → (∀ x, μ x ≠ 0 → C.chain.initialLaw x ≠ 0) →
      ((∀ (t : ℝ≥0) (y : E), ∑' x, (μ x : ℝ≥0∞) * C.transitionKernel t x y = μ y) ↔
        ∀ y, HasSum (fun x => (μ x : ℝ) * C.generator x y) 0)) := by
  classical
  refine ⟨?_, source_ctmc_invariant_imp_generator_zero C μ,
    fun hfin hch => source_ctmc_finite_invariant_iff_generator_zero C μ hfin hch⟩
  have hKtop : ∀ x y, S.transition x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← S.transition_row_sum x]; exact ENNReal.le_tsum y)
  have hgen : ∀ x y, sourceCtmcGenerator (fun _ => (1 : ℝ)) S.transition x y =
      greenGeneratorEntry S.transition x y := by
    intro x y; simp [sourceCtmcGenerator, greenGeneratorEntry, eq_comm]
  refine forall_congr' fun y => ?_
  have h := ctmc_flux_iff_hasSum (fun _ => (1 : ℝ)) S.transition μ (fun _ => one_pos) hKtop y
  simp only [ENNReal.ofReal_one, mul_one, hgen] at h
  exact h

end ProSto.Poisson
