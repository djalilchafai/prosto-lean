import ProSto.Poisson.SourceGeneratorToJumpChain
import ProSto.Poisson.SourcePoissonResidualPath
import ProSto.Poisson.CtmcSourceDivergenceCriterion

/-! ch-poisson.tex 1948–1954, 1997–1998, 2244–2250 (synthesis on
continuous-time Markov chains).

* the law of the trajectories is determined by `(λ, P)` and by `Q`
  (with the initial law), through the accepted whole-path uniqueness of
  `carac-L`;
* the construction from `(λ, P)` exists for every countable state space,
  stochastic kernel, positive rates and initial law (this is also the
  "construction from a kernel and a field of exponentials" of the continuous
  versions of the usual chains), and from a conservative `Q`;
* the trajectories are almost surely piecewise constant, right-continuous
  (locally constant on the right) with left limits (locally constant on the
  left);
* on a finite state space there is no explosion. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Line 1949: the law of the trajectories is given by `Q` (and the initial law). -/
theorem source_ctmc_law_by_generator (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E) (hν : C.chain.initialLaw = D.chain.initialLaw)
    (hQ : C.generator = D.generator) :
    C.chain.measure.map C.path = D.chain.measure.map D.path :=
  (carac_L_full_source_theorem C).2.2 D hν hQ

/-- Line 1948: the law of the trajectories is given by `(λ, P)` (and the
initial law), since `Q = D_λ(P - I)`. -/
theorem source_ctmc_law_by_rate_kernel (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E) (hν : C.chain.initialLaw = D.chain.initialLaw)
    (hr : C.rate = D.rate) (hP : C.chain.transition = D.chain.transition) :
    C.chain.measure.map C.path = D.chain.measure.map D.path := by
  apply source_ctmc_law_by_generator C D hν
  unfold SourceCtmcOriginalConstruction.generator
  rw [hr, hP]

/-- Lines 1952 and 2244–2248: from any stochastic kernel `P` on a countable
space, any positive rates `λ` and any initial law `ν`, the simulation
ingredients exist on an explicit product space: a Markov chain with initial
law `ν` and kernel `P`, and an independent field of independent exponential
clocks `A(x,k) ~ Exp(λ(x))`. Almost surely the clocks are positive, and before
the lifetime each time lies in exactly one holding interval, on which the
constructed process equals the corresponding chain state. -/
theorem source_ctmc_construction_from_rate_kernel
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) :
    ∃ (S : SourceMarkovProcess ((ℕ → E) × (E × ℕ → ℝ)) E) (A : E × ℕ → (ℕ → E) × (E × ℕ → ℝ) → ℝ),
      S.initialLaw = ν ∧ S.transition = K ∧ (∀ q, Measurable (A q)) ∧
      (∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure) ∧
      iIndepFun A S.measure ∧ IndepFun S.trajectory (fun ω q => A q ω) S.measure ∧
      (∀ᵐ ω ∂S.measure, ∀ t : ℝ≥0,
        (t : ℝ≥0∞) < nonExplosionTotalTime (sourceCtmcHolding (fun j ω => S.trajectory ω j) A) ω →
        ∃! n : ℕ,
          sourcePoissonArrival (fun k => sourceCtmcWait (fun j ω => S.trajectory ω j) A k ω) n ≤ t ∧
          (t : ℝ) < sourcePoissonArrival (fun k => sourceCtmcWait (fun j ω => S.trajectory ω j) A k ω) (n+1) ∧
          sourceCtmcActualPath S A ω t = S.trajectory ω n) := by
  have ne : Nonempty E := by
    by_contra he
    letI : IsEmpty E := not_nonempty_iff.mp he
    simpa using hν
  let L := canonicalSourceLaw ν hν K hK (Classical.choice ne)
  let M := Measure.infinitePi (fun q : E × ℕ => expMeasure (rate q.1))
  haveI (q : E × ℕ) : IsProbabilityMeasure (expMeasure (rate q.1)) :=
    isProbabilityMeasure_expMeasure (hr q.1)
  haveI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  let P := L.measure.prod M
  haveI : IsProbabilityMeasure L.measure := L.probability
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let S := sourceMarkovProcess_of_trajectory_law P inferInstance Prod.fst measurable_fst L
    (show P.map Prod.fst = L.measure from measurePreserving_fst.map_eq)
  let A := fun (q : E × ℕ) (ω : (ℕ → E) × (E × ℕ → ℝ)) => ω.2 q
  have hs : HasLaw Prod.snd M P := measurePreserving_snd.hasLaw
  have hA (q : E × ℕ) : HasLaw (A q) (expMeasure (rate q.1)) P :=
    (measurePreserving_eval_infinitePi (fun q : E × ℕ => expMeasure (rate q.1)) q).hasLaw.comp hs
  refine ⟨S, A, rfl, rfl, fun q => (measurable_pi_apply q).comp measurable_snd, hA, ?_, ?_, ?_⟩
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi hA measurable_snd.aemeasurable).mpr hs
  · exact indepFun_prod measurable_id measurable_id
  · haveI := S.probability
    filter_upwards [sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hA]
      with ω hp
    exact generator_path_before_lifetime S A ω hp

/-- Line 1953: the description by `Q` also yields the construction (up to the
lifetime) for every conservative generator and initial law. -/
theorem source_ctmc_construction_from_generator
    (Q : E → E → ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) :
    ∃ (S : SourceMarkovProcess ((ℕ → E) × (E × ℕ → ℝ)) E) (A : E × ℕ → (ℕ → E) × (E × ℕ → ℝ) → ℝ)
      (r : E → ℝ),
      S.initialLaw = ν ∧ sourceCtmcGenerator r S.transition = Q ∧
      (∀ q, HasLaw (A q) (expMeasure (r q.1)) S.measure) ∧
      iIndepFun A S.measure ∧ IndepFun S.trajectory (fun ω q => A q ω) S.measure ∧
      (∀ᵐ ω ∂S.measure, ∀ t : ℝ≥0,
        (t : ℝ≥0∞) < nonExplosionTotalTime (sourceCtmcHolding (fun j ω => S.trajectory ω j) A) ω →
        ∃! n : ℕ,
          sourcePoissonArrival (fun k => sourceCtmcWait (fun j ω => S.trajectory ω j) A k ω) n ≤ t ∧
          (t : ℝ) < sourcePoissonArrival (fun k => sourceCtmcWait (fun j ω => S.trajectory ω j) A k ω) (n+1) ∧
          sourceCtmcActualPath S A ω t = S.trajectory ω n) := by
  obtain ⟨S, A, r, h1, h2, -, -, h5, h6, h7, h8, -⟩ := source_generator_ctmc_existence Q hoff hrow ν hν
  exact ⟨S, A, r, h1, h2, h5, h6, h7, h8⟩

private theorem interval_unique (a : ℕ → ℝ) (ha : StrictMono a) {n m : ℕ} {s : ℝ}
    (h1 : a n ≤ s) (h2 : s < a (n + 1)) (h3 : a m ≤ s) (h4 : s < a (m + 1)) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (lt_of_lt_of_le h2 ((ha.monotone (Nat.succ_le_of_lt h)).trans h3)) (lt_irrefl _)
  · exact h
  · exact absurd (lt_of_lt_of_le h4 ((ha.monotone (Nat.succ_le_of_lt h)).trans h1)) (lt_irrefl _)

/-- Line 1954: almost surely the trajectories of the constructed process are
constant on each holding interval `[J_n, J_{n+1})` (piecewise constant),
locally constant on the right of every time (right-continuous) and locally
constant on the left of every positive time (left limits). -/
theorem source_ctmc_path_piecewise_constant_cadlag (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure,
      let J := sourcePoissonArrival
        (fun k => sourceCtmcWait (fun j ω => C.chain.trajectory ω j) C.waits k ω)
      (∀ (n : ℕ) (t : ℝ≥0), J n ≤ t → (t : ℝ) < J (n + 1) → C.path ω t = C.chain.trajectory ω n) ∧
      (∀ t : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < t + ε → C.path ω s = C.path ω t) ∧
      (∀ t : ℝ≥0, 0 < t → ∃ x : E, ∃ ε : ℝ, 0 < ε ∧
        ∀ s : ℝ≥0, (t : ℝ) - ε < s → s < t → C.path ω s = x) := by
  haveI := C.chain.probability
  filter_upwards [sourceCtmc_waits_positive_ae C.chain.measure (fun k ω => C.chain.trajectory ω k)
    C.waits C.rate C.rate_pos C.wait_law, C.nonexplosion] with ω hp hlife
  intro J
  have hJ : StrictMono J := sourcePoissonArrival_strictMono _ hp
  have hJ0 : J 0 = 0 := by simp [J, sourcePoissonArrival]
  have hb := generator_path_before_lifetime C.chain C.waits ω hp
  have hall : ∀ t : ℝ≥0, ∃ n, J n ≤ t ∧ (t : ℝ) < J (n + 1) ∧ C.path ω t = C.chain.trajectory ω n := by
    intro t
    obtain ⟨n, hn, -⟩ := hb t (by rw [hlife]; exact ENNReal.coe_lt_top)
    exact ⟨n, hn⟩
  have hpc : ∀ (n : ℕ) (t : ℝ≥0), J n ≤ t → (t : ℝ) < J (n + 1) →
      C.path ω t = C.chain.trajectory ω n := by
    intro n t h1 h2
    obtain ⟨m, hm1, hm2, hm3⟩ := hall t
    rw [hm3, interval_unique J hJ hm1 hm2 h1 h2]
  refine ⟨hpc, fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨n, h1, h2, h3⟩ := hall t
    refine ⟨J (n + 1) - t, by linarith, fun s hs hs' => ?_⟩
    rw [h3]
    exact hpc n s (h1.trans (by exact_mod_cast hs)) (by linarith)
  · obtain ⟨n, h1, h2, h3⟩ := hall t
    rcases lt_or_eq_of_le h1 with hlt | heq
    · refine ⟨C.chain.trajectory ω n, t - J n, by linarith, fun s hs hs' => ?_⟩
      exact hpc n s (by linarith) (lt_trans (by exact_mod_cast hs') h2)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        rcases n with _ | m
        · rw [hJ0] at heq; exact absurd heq.symm (by exact_mod_cast ht.ne')
        · exact ⟨m, rfl⟩
      refine ⟨C.chain.trajectory ω m, J (m + 1) - J m, by linarith [hJ (Nat.lt_succ_self m)],
        fun s hs hs' => ?_⟩
      exact hpc m s (by linarith) (by rw [heq]; exact_mod_cast hs')

/-- Lines 1997–1998: on a finite state space there is no explosion: for the
original chain and independent exponential clock array, `T_∞ = ∞` a.s. -/
theorem source_ctmc_finite_state_nonexplosion [Finite E] (C : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : E → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    ∀ᵐ ω ∂C.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞ := by
  haveI := C.probability
  have hZ (k : ℕ) : Measurable (fun ω => C.trajectory ω k) :=
    (measurable_pi_apply k).comp C.measurable_trajectory
  by_cases hE : Nonempty E
  · haveI : Fintype E := Fintype.ofFinite E
    obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ rate (Finset.univ_nonempty)
    exact sourceCtmc_nonexplosion_of_bounded_rates C.measure (fun k ω => C.trajectory ω k) hZ A hA
      rate hr hlaw hiA hZA (rate x0) (hr x0) (fun s => hx0 s (Finset.mem_univ s))
  · exact ae_of_all _ fun ω => absurd ⟨C.trajectory ω 0⟩ hE

end ProSto.Poisson
