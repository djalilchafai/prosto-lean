import ProSto.Markov.SourceWrightFisherClassification
import ProSto.Markov.SourceWrightFisherAbsorptionExamples
import ProSto.Markov.AbsorptionFullSourceTheorem
import ProSto.Markov.FosterFiniteHorizonMeanBound
import ProSto.Markov.SourceWrightFisherMutationExamples
import ProSto.Markov.SourceMarkovProcessCharacterization
import ProSto.Markov.ConstructCmPrefixToFiniteCoordinateMarginal
import ProSto.Markov.ConstructCmFiniteDimensionalLawExt
import Mathlib.Probability.Independence.InfinitePi
import ProSto.Markov.CvAperFullSourceTheorem
import ProSto.Markov.FiniteAndIidPositiveRecurrence
import ProSto.Markov.PeriodSourceCommunication
import ProSto.Markov.NaturalPositivePaths

/-! Wright–Fisher chain, `ch-markov.tex` lines 4282–4416 (round q5):

* aggregate absorption statement (lines 4282–4329) bound to the accepted
  Wright–Fisher modules;
* the mean extinction time `m(x) = E^x(T)` and its first-step equation
  `m(x) = 1 + ∑_y P(x,y) m(y)`, `x ∉ {0,d}` (lines 4346–4348), with `m` finite;
* the chain with mutations: irreducible, positive recurrent, aperiodic when
  `0 < p_AB p_BA < 1`, convergence in law to the unique invariant law
  (lines 4398–4400), and the i.i.d. case `q_AB = p_BA` (lines 4411–4413).

The population size `d` of the source is `N` (`N ≥ 1`). -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Markov

section Absorption
variable {N : ℕ} [NeZero N]

/-- The absorbing set `{0, d}` of the Wright–Fisher chain. -/
abbrev wrightFisherBoundary (N : ℕ) : Set (Fin (N+1)) := {0, Fin.last N}

/-- The mean extinction time `m(x) = E^x(T)`, `T = inf {n : X_n ∈ {0,d}}`
(the genuine expectation under the chain started at `x`, possibly `∞` a priori). -/
def wrightFisherMeanExtinction (N : ℕ) [NeZero N] (x : Fin (N+1)) : ℝ≥0∞ :=
  sourceFirstHitMean (wrightFisherKernel N) wrightFisherKernel_row_sum (wrightFisherBoundary N) x

private lemma wf_kernel_to_zero_lower (x : Fin (N+1)) (hx : x ∉ wrightFisherBoundary N) :
    ENNReal.ofReal ((1 / (N : ℝ)) ^ N) ≤ wrightFisherKernel N x 0 := by
  rw [(source_wright_fisher_matrix x 0).1, binomial_singleton]
  have hxN : x.val < N := by
    have h1 : x ≠ Fin.last N := fun h => hx (by simp [h])
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => h1 (Fin.ext (by simp [h])))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  apply ENNReal.ofReal_le_ofReal
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  change (1 / (N:ℝ)) ^ N ≤ (1 - ((x.val : ℝ) / N)) ^ N
  apply pow_le_pow_left₀ (by positivity)
  have : (x.val : ℝ) + 1 ≤ N := by exact_mod_cast hxN
  rw [le_sub_iff_add_le, ← add_div, div_le_one hNpos]
  linarith

/-- The mean extinction time is finite: `m(x) ≤ d^d` (a constant supersolution
of the source system, via the accepted Foster bound). -/
theorem wrightFisherMeanExtinction_le (x : Fin (N+1)) :
    wrightFisherMeanExtinction N x ≤ (N : ℝ≥0∞) ^ N := by
  classical
  let c : ℝ≥0∞ := (N : ℝ≥0∞) ^ N
  let g : Fin (N+1) → ℝ≥0∞ := fun y => if y ∈ wrightFisherBoundary N then 0 else c
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hW : ∀ z ∉ wrightFisherBoundary N, 1 + (∑' y, wrightFisherKernel N z y * g y) ≤ g z := by
    intro z hz
    rw [show g z = c from ite_eq_right hz]
    have hb : 1 ≤ c * wrightFisherKernel N z 0 := by
      calc (1 : ℝ≥0∞) = c * ENNReal.ofReal ((1 / (N : ℝ)) ^ N) := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hNpos]
            simp only [ENNReal.ofReal_one, ENNReal.ofReal_natCast, c, ← mul_pow]
            rw [ENNReal.mul_div_cancel (by simp [NeZero.ne N]) (by simp)]
            simp
        _ ≤ c * wrightFisherKernel N z 0 := by gcongr; exact wf_kernel_to_zero_lower z hz
    calc 1 + (∑' y, wrightFisherKernel N z y * g y)
        ≤ c * wrightFisherKernel N z 0 + (∑' y, wrightFisherKernel N z y * g y) := by gcongr
      _ = ∑' y, wrightFisherKernel N z y * ((if y = 0 then c else 0) + g y) := by
          simp_rw [mul_add, mul_ite, mul_zero]
          rw [ENNReal.tsum_add, tsum_ite_eq, mul_comm]
      _ ≤ ∑' y, wrightFisherKernel N z y * c := by
          apply ENNReal.tsum_le_tsum; intro y
          gcongr
          by_cases hy : y = 0
          · subst hy; simp [g]
          · simp only [g, hy, ite_false, zero_add]; split_ifs <;> simp
      _ = c := by rw [ENNReal.tsum_mul_right, wrightFisherKernel_row_sum, one_mul]
  have h := foster_sourceFirstHitMean_le (wrightFisherKernel N) wrightFisherKernel_row_sum
    (wrightFisherBoundary N) g hW x
  refine h.trans ?_
  simp only [g]; split_ifs <;> simp [c]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lines 4346–4348: by theorem `th:abs`, the mean extinction time
`m(x) = E^x(T)` satisfies `m(x) = 1 + ∑_y P(x,y) m(y)` for `x ∉ {0,d}`.
`m(x)` is the actual expectation of `T` for every Wright–Fisher chain started
at `x` (on any probability space); it vanishes on `{0,d}`, is finite, and the
equation also holds in real numbers. -/
theorem source_wrightFisher_mean_extinction_equation :
    (∀ (S : SourceMarkovProcess Ω (Fin (N+1))) (x : Fin (N+1)),
      S.initialLaw = constructCmPointInitialLaw x → S.transition = wrightFisherKernel N →
      (∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (wrightFisherBoundary N) (S.trajectory ω))
        ∂S.measure) = wrightFisherMeanExtinction N x) ∧
    (∀ x ∈ wrightFisherBoundary N, wrightFisherMeanExtinction N x = 0) ∧
    (∀ x ∉ wrightFisherBoundary N, wrightFisherMeanExtinction N x =
      1 + ∑' y, wrightFisherKernel N x y * wrightFisherMeanExtinction N y) ∧
    (∀ x, wrightFisherMeanExtinction N x < ⊤) ∧
    (∀ x ∉ wrightFisherBoundary N, (wrightFisherMeanExtinction N x).toReal =
      1 + ∑ y, (wrightFisherKernel N x y).toReal * (wrightFisherMeanExtinction N y).toReal) := by
  have hA := absorption_full_source_theorem (wrightFisherKernel N) wrightFisherKernel_row_sum
    (wrightFisherBoundary N)
  have hfin (x : Fin (N+1)) : wrightFisherMeanExtinction N x < ⊤ :=
    lt_of_le_of_lt (wrightFisherMeanExtinction_le x) (by simp)
  have hKfin (x y : Fin (N+1)) : wrightFisherKernel N x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [← wrightFisherKernel_row_sum x]; exact ENNReal.le_tsum y)
  refine ⟨fun S x hν hK => (absorption_source_process_values S _ wrightFisherKernel_row_sum _ x hν hK).2,
    hA.mean_boundary, hA.mean_step, hfin, fun x hx => ?_⟩
  have hs : wrightFisherMeanExtinction N x =
      1 + ∑' y, wrightFisherKernel N x y * wrightFisherMeanExtinction N y := hA.mean_step x hx
  rw [hs, tsum_fintype, ENNReal.toReal_add ENNReal.one_ne_top
    (ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top (hKfin x y) (hfin y).ne),
    ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (hKfin x y) (hfin y).ne)]
  simp [ENNReal.toReal_mul]

/-- Lines 4282–4329 (aggregate): the Wright–Fisher chain on `{0,…,d}` has the
binomial matrix; `0` and `d` are absorbing (hence recurrent) while `1,…,d-1`
communicate and are transient; the invariant laws are the mixtures of `δ_0`
and `δ_d`; for every chain with this matrix the extinction time is an a.s.
finite stopping time and the absorption probabilities by `d` and `0` are
`x/d` and `(d-x)/d`. -/
theorem source_wrightFisher_absorption_summary (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherKernel N x y) :
    (∀ x y, (wrightFisherKernel N x y).toReal =
      (N.choose y.val : ℝ) * ((x.val : ℝ) / N) ^ y.val * (1 - (x.val : ℝ) / N) ^ (N - y.val)) ∧
    (∀ y, wrightFisherKernel N 0 y = (if y = 0 then 1 else 0) ∧
      wrightFisherKernel N (Fin.last N) y = (if y = Fin.last N then 1 else 0)) ∧
    sourceStateRecurrent (wrightFisherKernel N) wrightFisherKernel_row_sum 0 ∧
    sourceStateRecurrent (wrightFisherKernel N) wrightFisherKernel_row_sum (Fin.last N) ∧
    (∀ x y : Fin (N+1), 0 < x.val → x.val < N → 0 < y.val → y.val < N →
      sourceKernelCommunicates (wrightFisherKernel N) x y) ∧
    (∀ x : Fin (N+1), 0 < x.val → x.val < N →
      sourceStateTransient (wrightFisherKernel N) wrightFisherKernel_row_sum x) ∧
    (∀ μ : Measure (Fin (N+1)), IsProbabilityMeasure μ →
      (InvariantENNWeight (wrightFisherKernel N) (fun z => μ {z}) ↔
        ∃ a : ℝ≥0∞, a ≤ 1 ∧ μ = a • Measure.dirac 0 + (1 - a) • Measure.dirac (Fin.last N))) ∧
    IsStoppingTime (sourceMarkovProcessFiltration S)
      (fun ω => sourcePathFirstHit (wrightFisherBoundary N) (S.trajectory ω)) ∧
    (∀ᵐ ω ∂S.measure, sourcePathFirstHit (wrightFisherBoundary N) (S.trajectory ω) < ⊤) ∧
    (∀ x : Fin (N+1), S.measure {ω | S.trajectory ω 0 = x} ≠ 0 →
      S.measure[{ω | ∃ n, S.trajectory ω n = Fin.last N} | {ω | S.trajectory ω 0 = x}] =
        ENNReal.ofReal ((x.val : ℝ) / N) ∧
      S.measure[{ω | ∃ n, S.trajectory ω n = 0} | {ω | S.trajectory ω 0 = x}] =
        ENNReal.ofReal (((N : ℝ) - x.val) / N)) := by
  obtain ⟨h1, h2, h3, h4⟩ := source_wright_fisher_classification (N := N)
  have hK' : ∀ x y, S.transition x y = wrightFisherRow x {y} := hK
  obtain ⟨hT1, hT2⟩ := source_wrightFisher_extinction_time S hK'
  refine ⟨fun x y => (source_wright_fisher_matrix x y).2, source_wright_fisher_endpoint_rows,
    h1, h2, h3, h4, fun μ hμ => @source_wright_fisher_invariant_laws N _ μ hμ, hT1, hT2,
    fun x hx => (source_wrightFisher_absorption_probabilities S hK' x).2.2 hx⟩



end Absorption

section ConstantRows
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Countable E]
  [MeasurableSingletonClass E]

/-- Marginal laws of a chain whose rows are all equal to `β`: the initial law
at time `0`, then `β`. -/
def constantRowMarginals (ν β : Measure E) (n : ℕ) : Measure E := if n = 0 then ν else β

instance (ν β : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure β] (n : ℕ) :
    IsProbabilityMeasure (constantRowMarginals ν β n) := by
  unfold constantRowMarginals; split_ifs <;> infer_instance

/-- A source chain all of whose transition rows equal the same law `β` has
the product path law `ν ⊗ β ⊗ β ⊗ ⋯` (`ν` the law of `X_0`): its coordinates are
independent, `X_0` has law `ν` and every `X_n`, `n ≥ 1`, has law `β`. -/
theorem sourceMarkov_constantRows_iid (S : SourceMarkovProcess Ω E) (β : Measure E)
    [IsProbabilityMeasure β] (hK : ∀ x y, S.transition x y = β {y}) :
    letI := S.probability
    S.measure.map S.trajectory =
      Measure.infinitePi (constantRowMarginals (S.measure.map (fun ω => S.trajectory ω 0)) β) ∧
    iIndepFun (fun n ω => S.trajectory ω n) S.measure ∧
    (∀ n, 1 ≤ n → S.measure.map (fun ω => S.trajectory ω n) = β) := by
  let := S.probability
  set ν := S.measure.map (fun ω => S.trajectory ω 0)
  have hX0 := sourceMarkovProcess_coordinate_measurable S 0
  have hpath : S.measure.map S.trajectory = Measure.infinitePi (constantRowMarginals ν β) := by
    apply pathMeasure_eq_of_all_finiteCoordinate_marginals
    · rw [Measure.map_apply S.measurable_trajectory MeasurableSet.univ]; simp
    intro s
    apply map_finiteCoordinates_eq_of_prefixAtom_eq
    intro n q
    have hatom : MeasurableSet (constructCmPrefixAtom n q) := by
      have : constructCmPrefixAtom n q = ⋂ j : Fin (n+1), (fun ω : ℕ → E => ω j.val) ⁻¹' {q j} := by
        ext ω; simp [constructCmPrefixAtom]
      rw [this]
      exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (measurableSet_singleton _)
    rw [Measure.map_apply S.measurable_trajectory hatom]
    change S.measure {ω | ∀ j : Fin (n+1), S.trajectory ω j.val = q j} = _
    rw [sourceMarkovProcess_prefix_probability]
    let t : ℕ → Set E := fun i => if h : i < n+1 then {q ⟨i, h⟩} else univ
    have hset : constructCmPrefixAtom n q = Set.pi (Finset.range (n+1) : Set ℕ) t := by
      ext ω
      simp only [constructCmPrefixAtom, mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio, t]
      constructor
      · intro h i hi; rw [dite_eq_left hi]; exact h ⟨i, hi⟩
      · intro h j; have := h j.val j.isLt; rw [dite_eq_left j.isLt] at this; exact this
    rw [hset, Measure.infinitePi_pi (μ := constantRowMarginals ν β) (fun i _ => by
      simp only [t]; split_ifs <;> simp)]
    rw [← Fin.prod_univ_eq_prod_range (fun i => constantRowMarginals ν β i (t i)), Fin.prod_univ_succ]
    congr 1
    · simp only [t, constantRowMarginals, Fin.val_zero, ite_true, ν]
      rw [dite_eq_left (Nat.succ_pos n), Measure.map_apply hX0 (measurableSet_singleton _), ← S.initial_atom]
      rfl
    · apply Finset.prod_congr rfl
      intro i _
      simp only [t, constantRowMarginals, Fin.val_succ, Nat.add_one_ne_zero, ite_false]
      rw [dite_eq_left (by omega), hK]
  have hmarg (n : ℕ) : S.measure.map (fun ω => S.trajectory ω n) = constantRowMarginals ν β n := by
    have : (fun ω => S.trajectory ω n) = (fun f : ℕ → E => f n) ∘ S.trajectory := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply n) S.measurable_trajectory, hpath,
      Measure.infinitePi_map_eval]
  refine ⟨hpath, ?_, fun n hn => by rw [hmarg, constantRowMarginals, ite_eq_right (by omega)]⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ S.measurable_trajectory.aemeasurable]
  simp_rw [hmarg]
  exact hpath

end ConstantRows

section Mutation
variable {N : ℕ} [NeZero N]

/-- The mutated Wright–Fisher kernel `P'(x,y)`. -/
def wrightFisherMutationKernel (pAB pBA : unitInterval) (x y : Fin (N+1)) : ℝ≥0∞ :=
  wrightFisherMutationRow pAB pBA x {y}

/-- Its real entries. -/
def wrightFisherMutationRealKernel (pAB pBA : unitInterval) (x y : Fin (N+1)) : ℝ :=
  (wrightFisherMutationRow pAB pBA x).real {y}

theorem wrightFisherMutationKernel_row_sum (pAB pBA : unitInterval) (x : Fin (N+1)) :
    ∑' y, wrightFisherMutationKernel pAB pBA x y = 1 :=
  probabilityMeasure_atom_sum _ inferInstance

theorem wrightFisherMutationRealKernel_nonneg (pAB pBA : unitInterval) (x y : Fin (N+1)) :
    0 ≤ wrightFisherMutationRealKernel pAB pBA x y := measureReal_nonneg

theorem wrightFisherMutationRealKernel_row_sum (pAB pBA : unitInterval) (x : Fin (N+1)) :
    ∑' y, wrightFisherMutationRealKernel pAB pBA x y = 1 := by
  rw [tsum_fintype]
  simp only [wrightFisherMutationRealKernel]
  rw [← measureReal_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
    (fun _ _ => measurableSet_singleton _)]
  simp only [Finset.mem_univ, Set.iUnion_true, Set.iUnion_of_singleton]
  simp

theorem realKernelENN_wrightFisherMutation (pAB pBA : unitInterval) :
    realKernelENN (wrightFisherMutationRealKernel (N := N) pAB pBA) =
      wrightFisherMutationKernel pAB pBA := by
  funext x y
  simp [realKernelENN, wrightFisherMutationRealKernel, wrightFisherMutationKernel, measureReal_def]

private def theta (pAB pBA : unitInterval) (x : Fin (N+1)) : ℝ :=
  wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA

private lemma theta_eq (pAB pBA : unitInterval) (x : Fin (N+1)) :
    theta pAB pBA x = (1 - (pAB : ℝ)) * ((x.val : ℝ) / N) + pBA * (1 - (x.val : ℝ) / N) := by
  simp [theta, wrightFisherMutationParameter, wrightFisherFrequency]

private lemma theta_mem (pAB pBA : unitInterval) (x : Fin (N+1)) :
    0 ≤ theta pAB pBA x ∧ theta pAB pBA x ≤ 1 :=
  ⟨(wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA).2.1,
    (wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA).2.2⟩

private lemma entry (pAB pBA : unitInterval) (x y : Fin (N+1)) :
    wrightFisherMutationKernel pAB pBA x y = ENNReal.ofReal ((N.choose y.val : ℝ) *
      (theta pAB pBA x) ^ y.val * (1 - theta pAB pBA x) ^ (N - y.val)) :=
  source_wrightFisherMutationRow_singleton pAB pBA x y

private lemma t_mem (x : Fin (N+1)) : 0 ≤ (x.val : ℝ) / N ∧ (x.val : ℝ) / N ≤ 1 :=
  ⟨(wrightFisherFrequency x).2.1, (wrightFisherFrequency x).2.2⟩

private lemma full_row (pAB pBA : unitInterval) (x : Fin (N+1))
    (h0 : 0 < theta pAB pBA x) (h1 : theta pAB pBA x < 1) (y : Fin (N+1)) :
    0 < wrightFisherMutationKernel pAB pBA x y := by
  rw [entry, ENNReal.ofReal_pos]
  have : (0 : ℝ) < N.choose y.val := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp y.isLt)
  have : (0 : ℝ) < 1 - theta pAB pBA x := by linarith
  positivity

private lemma theta_one (pAB pBA : unitInterval) (x : Fin (N+1)) (ha : (0 : ℝ) < pAB)
    (h : theta pAB pBA x = 1) : x = 0 ∧ (pBA : ℝ) = 1 := by
  rw [theta_eq] at h
  obtain ⟨t0, t1⟩ := t_mem x
  have hb1 : (pBA : ℝ) ≤ 1 := pBA.2.2
  have e : (pAB : ℝ) * ((x.val : ℝ) / N) + (1 - pBA) * (1 - (x.val : ℝ) / N) = 0 := by linarith
  have h1 : (pAB : ℝ) * ((x.val : ℝ) / N) = 0 := by nlinarith
  have ht : (x.val : ℝ) / N = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [div_eq_zero_iff] at ht
  refine ⟨Fin.ext ?_, ?_⟩
  · rcases ht with h | h
    · have h' : x.val = 0 := by exact_mod_cast h
      simpa using h'
    · exact absurd h hN
  · rw [show (x.val : ℝ) / N = 0 by rcases ht with h | h <;> simp [h]] at e
    linarith

private lemma theta_zero (pAB pBA : unitInterval) (x : Fin (N+1)) (hb : (0 : ℝ) < pBA)
    (h : theta pAB pBA x = 0) : x = Fin.last N ∧ (pAB : ℝ) = 1 := by
  rw [theta_eq] at h
  obtain ⟨t0, t1⟩ := t_mem x
  have ha1 : (pAB : ℝ) ≤ 1 := pAB.2.2
  have h1 : (pBA : ℝ) * (1 - (x.val : ℝ) / N) = 0 := by nlinarith
  have ht : (x.val : ℝ) / N = 1 := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [div_eq_one_iff_eq hN.ne'] at ht
  refine ⟨Fin.ext (by simp only [Fin.val_last]; exact_mod_cast ht), ?_⟩
  rw [show (x.val : ℝ) / N = 1 by rw [ht]; exact div_self hN.ne'] at h
  linarith

private lemma theta_zero_state (pAB pBA : unitInterval) : theta (N := N) pAB pBA 0 = pBA := by
  rw [theta_eq]; simp

private lemma theta_last_state (pAB pBA : unitInterval) :
    theta (N := N) pAB pBA (Fin.last N) = 1 - pAB := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [theta_eq]; simp [hN]

/-- Every state leads in one step to a state whose row charges every state. -/
private lemma good_successor (pAB pBA : unitInterval) (ha : (0 : ℝ) < pAB) (hb : (0 : ℝ) < pBA)
    (hab : (pAB : ℝ) * pBA < 1) (x : Fin (N+1)) :
    ∃ g, 0 < wrightFisherMutationKernel pAB pBA x g ∧
      ∀ y, 0 < wrightFisherMutationKernel pAB pBA g y := by
  obtain ⟨h0, h1⟩ := theta_mem pAB pBA x
  have ha1 : (pAB : ℝ) ≤ 1 := pAB.2.2
  have hb1 : (pBA : ℝ) ≤ 1 := pBA.2.2
  rcases h1.lt_or_eq with h1 | h1
  · rcases h0.lt_or_eq with h0 | h0
    · exact ⟨x, full_row pAB pBA x h0 h1 x, full_row pAB pBA x h0 h1⟩
    · obtain ⟨rfl, ha'⟩ := theta_zero pAB pBA x hb h0.symm
      have hb' : (pBA : ℝ) < 1 := by rw [ha'] at hab; linarith
      refine ⟨0, ?_, full_row pAB pBA 0 (by rw [theta_zero_state]; exact hb)
        (by rw [theta_zero_state]; exact hb')⟩
      rw [entry, ← h0]; simp
  · obtain ⟨rfl, hb'⟩ := theta_one pAB pBA x ha h1
    have ha' : (pAB : ℝ) < 1 := by rw [hb'] at hab; linarith
    refine ⟨Fin.last N, ?_, full_row pAB pBA _ (by rw [theta_last_state]; linarith)
      (by rw [theta_last_state]; linarith)⟩
    rw [entry, h1]; simp

private lemma power_pos (pAB pBA : unitInterval) (ha : (0 : ℝ) < pAB) (hb : (0 : ℝ) < pBA)
    (hab : (pAB : ℝ) * pBA < 1) (x y : Fin (N+1)) :
    0 < countableKernelPower (wrightFisherMutationKernel pAB pBA) 2 x y ∧
    0 < countableKernelPower (wrightFisherMutationKernel pAB pBA) 3 x y := by
  obtain ⟨g, hg, hgy⟩ := good_successor pAB pBA ha hb hab x
  have one (u v : Fin (N+1)) (h : 0 < wrightFisherMutationKernel pAB pBA u v) :
      0 < countableKernelPower (wrightFisherMutationKernel pAB pBA) 1 u v := by
    rwa [countableKernelPower_one]
  have h2 (u : Fin (N+1)) (v : Fin (N+1)) :
      0 < countableKernelPower (wrightFisherMutationKernel pAB pBA) 2 u v := by
    obtain ⟨g', hg', hg'y⟩ := good_successor pAB pBA ha hb hab u
    exact countableKernelPower_pos_concat _ 1 1 u g' v (one _ _ hg') (one _ _ (hg'y v))
  exact ⟨h2 x y, countableKernelPower_pos_concat _ 1 2 x g y (one _ _ hg) (h2 g y)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lines 4398–4400: if `0 < p_AB p_BA < 1`, the mutated chain is irreducible,
(positive) recurrent with finite mean return times, and aperiodic; it has a
unique invariant law `μ`, and every chain with the mutated kernel (any
probability space, any initial law) converges in law (in total variation, and
weakly in the discrete topology) to `μ`. -/
theorem source_wrightFisherMutation_ergodic (pAB pBA : unitInterval)
    (h0 : (0 : ℝ) < pAB * pBA) (h1 : (pAB : ℝ) * pBA < 1) :
    RealKernelIrreducible (wrightFisherMutationRealKernel (N := N) pAB pBA) ∧
    (∀ u v : Fin (N+1), ∃ n : ℕ, 0 < n ∧
      0 < countableKernelPower (wrightFisherMutationKernel pAB pBA) n u v) ∧
    CanonicalKernelRecurrent (wrightFisherMutationKernel (N := N) pAB pBA)
      (wrightFisherMutationKernel_row_sum pAB pBA) ∧
    (∀ x, canonicalMeanReturnTime (wrightFisherMutationKernel (N := N) pAB pBA)
      (wrightFisherMutationKernel_row_sum pAB pBA) x < ⊤) ∧
    (∀ z, sourceKernelPeriod (wrightFisherMutationRealKernel (N := N) pAB pBA) z = 1) ∧
    ∃ μ : Measure (Fin (N+1)), IsProbabilityMeasure μ ∧
      InvariantENNWeight (wrightFisherMutationKernel pAB pBA) (fun x => μ {x}) ∧
      (∀ ν : Measure (Fin (N+1)), IsProbabilityMeasure ν →
        InvariantENNWeight (wrightFisherMutationKernel pAB pBA) (fun x => ν {x}) → ν = μ) ∧
      ∀ (S : SourceMarkovProcess Ω (Fin (N+1))),
        S.transition = wrightFisherMutationKernel pAB pBA →
        Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
          (Measure.map (fun ω => S.trajectory ω n) S.measure) μ) atTop (𝓝 0) ∧
        (letI := S.probability
         ∀ hμ : IsProbabilityMeasure μ,
          Tendsto (fun n => (Measure.map (fun ω => S.trajectory ω n) S.measure).toProbabilityMeasure)
            atTop (𝓝 (@Measure.toProbabilityMeasure _ _ μ hμ))) := by
  classical
  have ha : (0 : ℝ) < pAB := by
    rcases (pAB.2.1).lt_or_eq with h | h
    · exact h
    · rw [← h] at h0; simp at h0
  have hb : (0 : ℝ) < pBA := by
    rcases (pBA.2.1).lt_or_eq with h | h
    · exact h
    · rw [← h] at h0; simp at h0
  set Kr := wrightFisherMutationRealKernel (N := N) pAB pBA
  set K := wrightFisherMutationKernel (N := N) pAB pBA
  have hKr := wrightFisherMutationRealKernel_nonneg (N := N) pAB pBA
  have hrow := wrightFisherMutationRealKernel_row_sum (N := N) pAB pBA
  have hE : realKernelENN Kr = K := realKernelENN_wrightFisherMutation pAB pBA
  have hsum := (realKernelPower_bounds_and_convolution_summable Kr hKr hrow).2
  have hpow (n : ℕ) (x y : Fin (N+1)) : 0 < realKernelPower Kr n x y ↔
      0 < countableKernelPower K n x y := by
    rw [realKernelPower_pos_iff_countableKernelPower_pos Kr hKr hsum, hE]
  have hp := power_pos (N := N) pAB pBA ha hb h1
  have hirrE : ∀ u v : Fin (N+1), ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v :=
    fun u v => ⟨2, two_pos, (hp u v).1⟩
  have hirr : RealKernelIrreducible Kr := fun u v => ⟨2, one_le_two, (hpow 2 u v).mpr (hp u v).1⟩
  have haper : ∀ z, sourceKernelPeriod Kr z = 1 := by
    intro z
    have h2 : 2 ∈ PositiveRealReturnTime Kr z := ⟨two_pos, (hpow 2 z z).mpr (hp z z).1⟩
    have h3 : 3 ∈ PositiveRealReturnTime Kr z := ⟨by norm_num, (hpow 3 z z).mpr (hp z z).2⟩
    have hg := (sourceKernelPeriod_gcd_of_nonempty Kr z ⟨2, h2⟩ (sourceKernelPeriod Kr z)).mpr dvd_rfl
    have d2 := hg 2 h2
    have d3 := hg 3 h3
    have : sourceKernelPeriod Kr z ∣ 1 := by
      have := Nat.dvd_sub d3 d2
      simpa using this
    exact Nat.dvd_one.mp this
  obtain ⟨hrec, hmean, π, ⟨hπinv, hπsum⟩, hπuniq⟩ :=
    finite_irreducible_positiveRecurrent K (wrightFisherMutationKernel_row_sum pAB pBA) hirrE 0
  let μ : Measure (Fin (N+1)) := ∑ x, π x • Measure.dirac x
  have hμs (y : Fin (N+1)) : μ {y} = π y := by
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply, Set.mem_singleton_iff,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    rw [← Set.iUnion_of_singleton (α := Fin (N+1)), measure_iUnion
      (fun i j hij => Set.disjoint_singleton.mpr hij) (fun _ => measurableSet_singleton _)]
    simp_rw [hμs]; exact hπsum
  have hμinv : InvariantENNWeight K (fun x => μ {x}) := by simp_rw [hμs]; exact hπinv
  refine ⟨hirr, hirrE, hrec, hmean, haper, μ, hμprob, hμinv, ?_, ?_⟩
  · intro ν hν hνinv
    have hsν : (∑' y, ν {y}) = 1 := probabilityMeasure_atom_sum ν hν
    have := hπuniq (fun x => ν {x}) ⟨hνinv, hsν⟩
    apply Measure.ext_of_singleton
    intro y
    rw [hμs, ← this]
  · intro S hS
    have hS' : S.transition = realKernelENN Kr := by rw [hE]; exact hS
    have hInv' : InvariantENNWeight (realKernelENN Kr) (fun x => μ {x}) := by rw [hE]; exact hμinv
    have hpos : ∀ x, canonicalMeanReturnTime (realKernelENN Kr) (sourcePeriodENN_rows Kr hKr hrow) x < ⊤ :=
      (finite_irreducible_positiveRecurrent (realKernelENN Kr) (sourcePeriodENN_rows Kr hKr hrow)
        (by rw [hE]; exact hirrE) 0).2.1
    refine ⟨(sourceMarkov_cv_aper_full_source_theorem S Kr hKr hrow hirr 0 (haper 0) hpos hS'
      μ hμprob hInv').1, fun hμ => ?_⟩
    exact sourceMarkov_cv_aper_weak_full_source S Kr hKr hrow hirr 0 (haper 0) hpos hS' μ hμ
      (by rw [hE]; exact hμinv)

/-- Lines 4411–4413: when `q_AB = p_BA` (i.e. `p_AB + p_BA = 1`), every row
of the mutated kernel is `Bin(d, p_BA)`; hence, for every chain with this
kernel, the variables `X'_0, X'_1, X'_2, …` are independent and
`X'_n ∼ Bin(d, p_BA)` for `n ≥ 1`: `(X'_n)_{n ≥ 1}` is i.i.d. `Bin(d,p_BA)` and
independent of `X'_0`. -/
theorem source_wrightFisherMutation_iid (pAB pBA : unitInterval)
    (hq : 1 - (pAB : ℝ) = pBA) (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hS : S.transition = wrightFisherMutationKernel pAB pBA) :
    (∀ x : Fin (N+1), (wrightFisherMutationRow pAB pBA x).map Fin.val = Bin(N, pBA)) ∧
    iIndepFun (fun n ω => S.trajectory ω n) S.measure ∧
    ∀ n, 1 ≤ n → S.measure.map (fun ω => (S.trajectory ω n).val) = Bin(N, pBA) := by
  have hθ (x : Fin (N+1)) : wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA = pBA := by
    apply Subtype.ext
    have := theta_eq pAB pBA x
    simp only [theta] at this
    rw [this, hq]; ring
  have hrow (x : Fin (N+1)) : (wrightFisherMutationRow pAB pBA x).map Fin.val = Bin(N, pBA) := by
    have := (source_wrightFisherMutationRow_binomial pAB pBA x).1
    rw [this, hθ]
  have hrows (x y : Fin (N+1)) : S.transition x y = wrightFisherMutationRow pAB pBA 0 {y} := by
    rw [hS]
    simp only [wrightFisherMutationKernel]
    have hpre : (Fin.val : Fin (N+1) → ℕ) ⁻¹' {y.val} = {y} := by ext z; simp [Fin.ext_iff]
    rw [← hpre, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hrow, hrow]
  obtain ⟨-, hind, hlaw⟩ := sourceMarkov_constantRows_iid S (wrightFisherMutationRow pAB pBA 0) hrows
  refine ⟨hrow, hind, fun n hn => ?_⟩
  have hc : (fun ω => (S.trajectory ω n).val) = Fin.val ∘ (fun ω => S.trajectory ω n) := rfl
  rw [hc, ← Measure.map_map (measurable_of_countable Fin.val)
    (sourceMarkovProcess_coordinate_measurable S n), hlaw n hn, hrow]

/-- Lines 4384–4416 (aggregate): for `0 < p_AB p_BA < 1` and every chain `X'`
with the mutated kernel (one generation = resampling then independent
mutations), `Loi(X'_{n+1} | X'_n = x') = Bin(d, p_BA + (q_AB - p_BA) x'/d)`;
`0` and `d` are not absorbing; the chain is irreducible, positive recurrent and
aperiodic and converges in law to its unique invariant law `μ`; it is neither a
sub- nor a supermartingale, with `E(X'_{n+1} | X'_n) = d p_BA + (q_AB - p_BA) X'_n`;
the mean of `μ` is `d p_BA / (p_AB + p_BA)`; and when `q_AB = p_BA` the
variables `X'_n` are independent with `X'_n ∼ Bin(d, p_BA)` for `n ≥ 1`. -/
theorem source_wrightFisherMutation_equilibrium_summary (pAB pBA : unitInterval)
    (h0 : (0 : ℝ) < pAB * pBA) (h1 : (pAB : ℝ) * pBA < 1)
    (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hS : S.transition = wrightFisherMutationKernel pAB pBA) :
    (∀ x : Fin (N+1), (wrightFisherMutationRow pAB pBA x).map Fin.val =
      Bin(N, wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA) ∧
      ((wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA : unitInterval) : ℝ) =
        pBA + ((1 - (pAB : ℝ)) - pBA) * ((x.val : ℝ) / N)) ∧
    wrightFisherMutationRow (N := N) pAB pBA 0 {0} < 1 ∧
    wrightFisherMutationRow pAB pBA (Fin.last N) {Fin.last N} < 1 ∧
    RealKernelIrreducible (wrightFisherMutationRealKernel (N := N) pAB pBA) ∧
    (∀ x, canonicalMeanReturnTime (wrightFisherMutationKernel (N := N) pAB pBA)
      (wrightFisherMutationKernel_row_sum pAB pBA) x < ⊤) ∧
    (∀ z, sourceKernelPeriod (wrightFisherMutationRealKernel (N := N) pAB pBA) z = 1) ∧
    (∀ n, S.measure[fun ω => ((S.trajectory ω (n+1)).val : ℝ) | sourceMarkovProcessFiltration S n]
      =ᵐ[S.measure] fun ω => N * (pBA : ℝ) + ((1 - (pAB : ℝ)) - pBA) * (S.trajectory ω n).val) ∧
    ¬ Submartingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) S.measure ∧
    ¬ Supermartingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) S.measure ∧
    (∃ μ : Measure (Fin (N+1)), IsProbabilityMeasure μ ∧
      InvariantENNWeight (wrightFisherMutationKernel pAB pBA) (fun x => μ {x}) ∧
      (∀ ν : Measure (Fin (N+1)), IsProbabilityMeasure ν →
        InvariantENNWeight (wrightFisherMutationKernel pAB pBA) (fun x => ν {x}) → ν = μ) ∧
      Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
          (Measure.map (fun ω => S.trajectory ω n) S.measure) μ) atTop (𝓝 0) ∧
      ∑ x : Fin (N+1), (x.val : ℝ) * μ.real {x} = N * pBA / (pAB + pBA)) ∧
    (1 - (pAB : ℝ) = pBA →
      iIndepFun (fun n ω => S.trajectory ω n) S.measure ∧
      ∀ n, 1 ≤ n → S.measure.map (fun ω => (S.trajectory ω n).val) = Bin(N, pBA)) := by
  have ha : (0 : ℝ) < pAB := by
    rcases (pAB.2.1).lt_or_eq with h | h
    · exact h
    · rw [← h] at h0; simp at h0
  have hb : (0 : ℝ) < pBA := by
    rcases (pBA.2.1).lt_or_eq with h | h
    · exact h
    · rw [← h] at h0; simp at h0
  have hK : ∀ x y, S.transition x y = wrightFisherMutationRow pAB pBA x {y} := by
    intro x y; rw [hS]; rfl
  obtain ⟨hirr, -, -, hmean, haper, μ, hμ, hinv, huniq, hconv⟩ :=
    source_wrightFisherMutation_ergodic (N := N) (Ω := Ω) pAB pBA h0 h1
  obtain ⟨hns, hnp⟩ := source_wrightFisherMutation_not_sub_super S pAB pBA ha hb hK
  refine ⟨fun x => ⟨(source_wrightFisherMutationRow_binomial pAB pBA x).1,
      (source_wrightFisherMutationRow_binomial pAB pBA x).2.2⟩,
    (source_wrightFisherMutation_not_absorbing pAB pBA).1 hb,
    (source_wrightFisherMutation_not_absorbing pAB pBA).2 ha, hirr, hmean, haper,
    source_wrightFisherMutation_condExp S pAB pBA hK, hns, hnp,
    ⟨μ, hμ, hinv, huniq, (hconv S hS).1, ?_⟩,
    fun hq => (source_wrightFisherMutation_iid pAB pBA hq S hS).2⟩
  -- the mean of the invariant law
  have hsum : ∑ y : Fin (N+1), μ.real {y} = 1 := by
    rw [← measureReal_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
      (fun _ _ => measurableSet_singleton _)]
    simp only [Finset.mem_univ, Set.iUnion_true, Set.iUnion_of_singleton]
    simp
  have hfin (y : Fin (N+1)) : μ {y} ≠ ⊤ := measure_ne_top _ _
  have hKfin (x y : Fin (N+1)) : wrightFisherMutationKernel pAB pBA x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [← wrightFisherMutationKernel_row_sum pAB pBA x]; exact ENNReal.le_tsum y)
  have hinvR : ∀ x, ∑ y, μ.real {y} * (wrightFisherMutationRow pAB pBA y).real {x} = μ.real {x} := by
    intro x
    have h := hinv x
    rw [tsum_fintype] at h
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (hKfin y x) (hfin y))] at this
    simp only [ENNReal.toReal_mul] at this
    rw [measureReal_def, ← this]
    simp only [measureReal_def, wrightFisherMutationKernel]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hm := (source_wrightFisherMutation_invariant_mean pAB pBA (fun y => μ.real {y}) hsum hinvR).2.2.2
    (by linarith)
  exact hm

end Mutation

end ProSto.Markov
