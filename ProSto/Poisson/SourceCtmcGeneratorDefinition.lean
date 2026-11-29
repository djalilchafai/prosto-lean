import ProSto.Poisson.GeneratorSimulationFullSourceTheorem
import ProSto.Markov.SourceDiscreteJumpGeneratorRows

/-! Source bindings for ch-poisson.tex lines 1573–1612: the generator
(Q-matrix) of the continuous-time Markov chain built from `(λ, P)`, its
matrix form `Q = D_λ (P − I)`, its characteristic properties, and the jump
times `S_n` of the actual process.

The chain is the accepted original construction `SourceCtmcOriginalConstruction`
(primitive chain `Z` with kernel `P`, independent exponential array with
strictly positive rates `λ`, standing nonexplosion assumption).  Real matrix
entries of `P` are the `toReal` of its `ℝ≥0∞` entries (all finite). -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Real entries of the transition kernel (finite since rows sum to one). -/
def sourceGenKernelReal (C : SourceCtmcOriginalConstruction Ω E) (x y : E) : ℝ :=
  (C.chain.transition x y).toReal

/-- The original total explosion time `T_∞ = Σ_k` holding times. -/
def sourceGenExplosionTime (C : SourceCtmcOriginalConstruction Ω E) (ω : Ω) : ℝ≥0∞ :=
  nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.chain.trajectory ω k) C.waits) ω

/-- Lines 1573–1577: under the standing nonexplosion assumption
`P(T_∞ = ∞) = 1`, almost surely every real time `t ≥ 0` lies in a unique
inter-arrival interval `[T_n, T_{n+1})` of the construction, and the process
there equals `Z_n`: `X_t` is well defined for every `t ∈ ℝ_+`. -/
theorem source_gen_defined_all_times (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ᵐ ω ∂C.chain.measure, sourceGenExplosionTime C ω = ∞) ∧
    ∀ᵐ ω ∂C.chain.measure, ∀ t : ℝ≥0, ∃! n : ℕ,
      sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) n
          ≤ t ∧
      (t : ℝ) < sourcePoissonArrival
          (fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) (n+1) ∧
      C.path ω t = C.chain.trajectory ω n := by
  let _ := C.chain.probability
  refine ⟨C.nonexplosion, ?_⟩
  filter_upwards [sourceCtmc_waits_positive_ae C.chain.measure (fun k ω => C.chain.trajectory ω k)
    C.waits C.rate C.rate_pos C.wait_law, C.nonexplosion] with ω hp ht
  intro t
  obtain ⟨n, hn, huniq⟩ := sourceCtmc_all_times_clock (fun k ω => C.chain.trajectory ω k) C.waits ω
    hp ht t
  refine ⟨n, ⟨hn.1, hn.2, ?_⟩, fun m hm => huniq m ⟨hm.1, hm.2.1⟩⟩
  have he := sourcePoissonCount_eq_iff_bracket
    (fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) t t.prop hp
    (sourceCtmc_arrivals_unbounded (fun k ω => C.chain.trajectory ω k) C.waits ω hp ht)
  change C.chain.trajectory ω (sourcePoissonCount _ t) = _
  rw [(he n).mpr hn]

/-- Lines 1577–1586: the generator `Q` is defined entrywise by
`Q(x,y) = λ(x)P(x,y)` for `x ≠ y` and `Q(x,x) = λ(x)(P(x,x)-1)`. -/
theorem source_gen_generator_entries (C : SourceCtmcOriginalConstruction Ω E) (x y : E) :
    C.generator x y =
      if x ≠ y then C.rate x * sourceGenKernelReal C x y
      else C.rate x * (sourceGenKernelReal C x x - 1) := by
  unfold SourceCtmcOriginalConstruction.generator sourceCtmcGenerator sourceGenKernelReal
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The diagonal matrix `D_λ(x,y) = λ(x) 1_{x=y}` (line 1591). -/
def sourceGenRateDiagonal (C : SourceCtmcOriginalConstruction Ω E) (x y : E) : ℝ :=
  if x = y then C.rate x else 0

/-- Lines 1587–1592: `D_λ` takes values in `ℝ_+`, and the matrix product
`D_λ(P − I)` (a countable sum with a single nonzero term) equals `Q`. -/
theorem source_gen_generator_matrix_form (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ x y, 0 ≤ sourceGenRateDiagonal C x y) ∧
    ∀ x y, HasSum (fun z => sourceGenRateDiagonal C x z *
      (sourceGenKernelReal C z y - if z = y then 1 else 0)) (C.generator x y) := by
  classical
  refine ⟨fun x y => by unfold sourceGenRateDiagonal; split_ifs <;> simp [(C.rate_pos x).le], ?_⟩
  intro x y
  have h : (fun z => sourceGenRateDiagonal C x z *
      (sourceGenKernelReal C z y - if z = y then 1 else 0)) =
      fun z => if z = x then C.rate x * (sourceGenKernelReal C x y - if x = y then 1 else 0) else 0 := by
    funext z
    unfold sourceGenRateDiagonal
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz, Ne.symm hz]
  rw [h]
  convert hasSum_ite_eq x (C.rate x * (sourceGenKernelReal C x y - if x = y then 1 else 0)) using 1
  unfold SourceCtmcOriginalConstruction.generator sourceCtmcGenerator sourceGenKernelReal
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

/-- Lines 1593–1595: `P − I` is the generator of the discrete-time chain with
kernel `P` (the generator `L = P − I` of ch-markov, `greenGeneratorEntry`), and
`Q = D_λ L` row by row. -/
theorem source_gen_generator_discrete_generator (C : SourceCtmcOriginalConstruction Ω E)
    (x y : E) :
    ProSto.Markov.greenGeneratorEntry C.chain.transition x y =
      sourceGenKernelReal C x y - (if x = y then 1 else 0) ∧
    C.generator x y = C.rate x * ProSto.Markov.greenGeneratorEntry C.chain.transition x y := by
  refine ⟨rfl, ?_⟩
  unfold SourceCtmcOriginalConstruction.generator sourceCtmcGenerator
    ProSto.Markov.greenGeneratorEntry
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Lines 1596–1601: the characteristic properties of a generator:
(i) `Q(x,x) ≤ 0`, (ii) `Q(x,y) ≥ 0` for `x ≠ y`, (iii) `Σ_y Q(x,y) = 0`. -/
theorem source_gen_generator_properties (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ x, C.generator x x ≤ 0) ∧ (∀ x y, x ≠ y → 0 ≤ C.generator x y) ∧
    (∀ x, HasSum (C.generator x) 0) := by
  classical
  have hle (x y : E) : C.chain.transition x y ≤ 1 := by
    rw [← C.chain.transition_row_sum x]; exact ENNReal.le_tsum y
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun x => ?_⟩
  · rw [source_gen_generator_entries]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    apply mul_nonpos_of_nonneg_of_nonpos (C.rate_pos x).le
    have : sourceGenKernelReal C x x ≤ 1 := by
      unfold sourceGenKernelReal
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle x x)
    linarith
  · rw [source_gen_generator_entries, ite_eq_left hxy]
    exact mul_nonneg (C.rate_pos x).le ENNReal.toReal_nonneg
  · obtain ⟨-, -, hs⟩ := ProSto.Markov.discrete_jump_generator_entries C.chain.transition
      C.chain.transition_row_sum x
    have := hs.mul_left (C.rate x)
    rw [mul_zero] at this
    convert this using 1
    funext y
    exact (source_gen_generator_discrete_generator C x y).2

/-- The jump times `S_n` of the actual process (lines 1602–1611). -/
abbrev sourceGenJumpTime (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  sourceCtmcActualJumpTime C.chain C.waits n ω

/-- Lines 1602–1611: the jump times, valued in `ℝ_+ ∪ {∞}`, satisfy `S_0 = 0`
and `S_{n+1} = inf{t > S_n : X_t ≠ X_{S_n}}` with `inf ∅ = ∞`. -/
theorem source_gen_jump_times_definition (C : SourceCtmcOriginalConstruction Ω E) (ω : Ω) :
    sourceGenJumpTime C 0 ω = 0 ∧
    (∀ n, sourceGenJumpTime C (n+1) ω =
      ⨅ t : {t : ℝ≥0 | sourceGenJumpTime C n ω < (t : ℝ≥0∞) ∧
        C.path ω t ≠ C.path ω (sourceGenJumpTime C n ω).toNNReal}, (t.val : ℝ≥0∞)) ∧
    (∀ n, {t : ℝ≥0 | sourceGenJumpTime C n ω < (t : ℝ≥0∞) ∧
        C.path ω t ≠ C.path ω (sourceGenJumpTime C n ω).toNNReal} = ∅ →
      sourceGenJumpTime C (n+1) ω = ∞) := by
  refine ⟨rfl, fun n => rfl, fun n hn => ?_⟩
  change ⨅ t : {t : ℝ≥0 | _}, _ = _
  have : IsEmpty {t : ℝ≥0 | sourceGenJumpTime C n ω < (t : ℝ≥0∞) ∧
      C.path ω t ≠ C.path ω (sourceGenJumpTime C n ω).toNNReal} :=
    Set.isEmpty_coe_sort.mpr hn
  exact iInf_of_empty (ι := {t : ℝ≥0 | sourceGenJumpTime C n ω < (t : ℝ≥0∞) ∧
      C.path ω t ≠ C.path ω (sourceGenJumpTime C n ω).toNNReal}) _

/-- Lines 1611–1612: almost surely the jump times are strictly increasing as
long as they are finite, and once equal to `∞` they stay equal to `∞`. -/
theorem source_gen_jump_times_strict_then_infinite (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure, ∀ n,
      (sourceGenJumpTime C n ω ≠ ∞ → sourceGenJumpTime C n ω < sourceGenJumpTime C (n+1) ω) ∧
      (sourceGenJumpTime C n ω = ∞ → sourceGenJumpTime C (n+1) ω = ∞) := by
  let _ := C.chain.probability
  filter_upwards [sourceCtmcActualJumpTime_eq_embedded_ae C.chain C.waits C.rate C.rate_pos
    C.wait_law C.nonexplosion, sourceCtmc_waits_positive_ae C.chain.measure
    (fun k ω => C.chain.trajectory ω k) C.waits C.rate C.rate_pos C.wait_law] with ω he hp
  intro n
  refine ⟨fun hfin => ?_, fun hinf => ?_⟩
  · simp only [sourceGenJumpTime, he] at hfin ⊢
    change sourceCtmcClockAt _ (sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n) ≠ ∞ at hfin
    change sourceCtmcClockAt _ (sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n) <
      sourceCtmcClockAt _ (sourceCtmcEmbeddedIndex (C.chain.trajectory ω) (n+1))
    cases hu : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n with
    | top => rw [hu] at hfin; simp [sourceCtmcClockAt] at hfin
    | coe u =>
      cases hv : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) (n+1) with
      | top => simp [sourceCtmcClockAt]
      | coe v =>
        have huv := sourceCtmcEmbeddedIndex_strict_of_finite_next _ n u v hu hv
        have hlt := sourcePoissonArrival_strictMono _ hp huv
        simp only [sourceCtmcClockAt]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sourceCtmcArrival_nonneg _ hp u)).mpr hlt
  · change sourceCtmcFirstContinuousChange _ (sourceCtmcActualJumpTime C.chain C.waits n ω) = ∞
    rw [show sourceCtmcActualJumpTime C.chain C.waits n ω = ∞ from hinf]
    exact sourceCtmcFirstContinuousChange_top _

end ProSto.Poisson
