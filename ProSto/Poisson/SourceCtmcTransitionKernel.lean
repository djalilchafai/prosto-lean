import ProSto.Poisson.GeneratorSimulationFullSourceTheorem
import ProSto.Poisson.SourceNonExplosionCriterionStatement

/-! Source bindings for ch-poisson.tex lines 1872–1890 (beginning of the
section `semi-groupe et équations de Kolmogorov`): the actual non-explosive
continuous-time chain `X = C.path` of the original construction, the
generator `Q = D_λ(P-I)` characterizing the trajectory law, the transition
kernel `P_t(x,y) = ℙ(X_t=y | X_0=x)` (elementary conditional probability),
`P_0 = I`, `𝔼 f(X_t) = ∑_{x,y} ν(x)P_t(x,y)f(y)` for nonnegative and for
bounded `f`, and `X_t ∼ νP_t`. The conditional probability is only defined
(source and Lean alike) for states `x` charged by `ν = Loi(X_0)`; the
statements about rows are made for those `x`. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

namespace SourceCtmcOriginalConstruction

/-- `P_t(x,y) = ℙ(X_t = y | X_0 = x)` for the actual process. -/
def transitionKernel (C : SourceCtmcOriginalConstruction Ω E) (t : ℝ≥0) (x y : E) : ℝ≥0∞ :=
  C.chain.measure[{ω | C.path ω t = y} | {ω | C.path ω 0 = x}]

theorem path_measurable (C : SourceCtmcOriginalConstruction Ω E) (t : ℝ≥0) :
    Measurable (fun ω => C.path ω t) := by
  have hev : Measurable (fun p : (ℕ → E) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left (fun u => measurable_pi_apply u)
  have hZ (k : ℕ) : Measurable (fun ω => C.chain.trajectory ω k) :=
    (measurable_pi_apply k).comp C.chain.measurable_trajectory
  have hw : Measurable (fun ω k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) :=
    measurable_pi_iff.mpr (fun k => sourceCtmcWait_measurable _ hZ C.waits C.measurable_waits k)
  exact hev.comp (C.chain.measurable_trajectory.prodMk ((measurable_sourcePoissonCount t).comp hw))

theorem path_zero_ae (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure, C.path ω 0 = C.chain.trajectory ω 0 := by
  filter_upwards [(source_ctmc_trajectory_piecewise_constant C.chain C.waits C.rate C.rate_pos
    C.wait_law).1] with ω hω
  exact hω.2.2.2.2.1

/-- `ν(x) = ℙ(X_0 = x)` is the initial law of the original chain. -/
theorem initial_law_path (C : SourceCtmcOriginalConstruction Ω E) (x : E) :
    C.chain.measure {ω | C.path ω 0 = x} = C.chain.initialLaw x := by
  rw [← C.chain.initial_atom x]
  apply measure_congr
  filter_upwards [C.path_zero_ae] with ω hω
  simp only [Set.mem_ofPred_eq, hω]

theorem joint_eq (C : SourceCtmcOriginalConstruction Ω E) (t : ℝ≥0) (x y : E) :
    C.chain.measure ({ω | C.path ω 0 = x} ∩ {ω | C.path ω t = y}) =
      C.chain.initialLaw x * C.transitionKernel t x y := by
  let := C.chain.probability
  have hm : MeasurableSet {ω | C.path ω 0 = x} :=
    (measurableSet_singleton x).preimage (C.path_measurable 0)
  by_cases hx : C.chain.initialLaw x = 0
  · rw [hx, zero_mul]
    exact measure_mono_null Set.inter_subset_left ((C.initial_law_path x).trans hx)
  · unfold transitionKernel
    rw [cond_apply hm, C.initial_law_path, ← mul_assoc,
      ENNReal.mul_inv_cancel hx (by
        have := C.chain.initial_atom x
        rw [← this]; exact measure_ne_top _ _), one_mul]

end SourceCtmcOriginalConstruction

open SourceCtmcOriginalConstruction

/-- ch-poisson.tex 1872–1879. The actual chain is built from `λ` and `P`;
its generator is `Q = D_λ(P-I)`, i.e. `Q(x,y) = λ(x)(P(x,y) - 1_{x=y})`; under
the standing assumption `T_∞ = ∞` a.s., the law of the whole trajectory
`(X_t)_{t≥0}` depends only on the initial law and `Q` (theorem `carac-L`),
also across different original probability spaces. -/
theorem source_ctmc_generator_characterizes_path_law (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ x y, C.generator x y =
      C.rate x * ((C.chain.transition x y).toReal - if y = x then 1 else 0)) ∧
    (∀ᵐ ω ∂C.chain.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.chain.trajectory ω k) C.waits) ω = ∞) ∧
    (∀ D : SourceCtmcOriginalConstruction Ω' E, C.chain.initialLaw = D.chain.initialLaw →
      C.generator = D.generator → C.chain.measure.map C.path = D.chain.measure.map D.path) :=
  ⟨fun _ _ => rfl, C.nonexplosion, (carac_L_full_source_theorem (Ω' := Ω') C).2.2⟩

/-- ch-poisson.tex 1880–1885. `P_t(x,y) ∈ [0,1]`; for every `x` charged by
`ν`, `P_t(x,·)` is a probability on `E`; `ν(x) = ℙ(X_0=x)` is the initial law;
and `P_0 = I` on charged states. -/
theorem source_ctmc_transition_kernel_basic (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ t x y, C.transitionKernel t x y ≤ 1) ∧
    (∀ x, C.chain.measure {ω | C.path ω 0 = x} = C.chain.initialLaw x) ∧
    (∀ t x, C.chain.initialLaw x ≠ 0 → ∑' y, C.transitionKernel t x y = 1) ∧
    (∀ x y, C.chain.initialLaw x ≠ 0 → C.transitionKernel 0 x y = if x = y then 1 else 0) := by
  let := C.chain.probability
  have hm (t : ℝ≥0) (x : E) : MeasurableSet {ω | C.path ω t = x} :=
    (measurableSet_singleton x).preimage (C.path_measurable t)
  refine ⟨fun t x y => ?_, C.initial_law_path, fun t x hx => ?_, fun x y hx => ?_⟩
  · unfold transitionKernel
    exact prob_le_one
  · have hne : C.chain.measure {ω | C.path ω 0 = x} ≠ 0 := by rwa [C.initial_law_path]
    have := ProbabilityTheory.cond_isProbabilityMeasure (μ := C.chain.measure) hne
    unfold transitionKernel
    rw [← measure_iUnion (f := fun y => {ω | C.path ω t = y}) (fun a b hab => Set.disjoint_left.2 fun ω ha hb => hab (ha.symm.trans hb))
      (fun y => hm t y)]
    have : (⋃ y, {ω | C.path ω t = y}) = Set.univ := by ext ω; simp
    rw [this, measure_univ]
  · have hne : C.chain.measure {ω | C.path ω 0 = x} ≠ 0 := by rwa [C.initial_law_path]
    unfold transitionKernel
    rw [cond_apply (hm 0 x)]
    split_ifs with hxy
    · subst hxy
      rw [Set.inter_self, ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]
    · have : {ω | C.path ω 0 = x} ∩ {ω | C.path ω 0 = y} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2; exact hxy (h1.symm.trans h2)
      rw [this, measure_empty, mul_zero]

/-- ch-poisson.tex 1886–1890. For every `t`, `ℙ(X_t=y) = ∑_x ν(x)P_t(x,y)`,
i.e. `X_t ∼ νP_t`; for every `f : E → [0,∞]`,
`𝔼 f(X_t) = ∑_{x,y} ν(x)P_t(x,y)f(y)`; for every bounded `f : E → ℝ`, the
family `ν(x)P_t(x,y)f(y)` is summable over `E × E` and
`𝔼 f(X_t) = ∑_{(x,y)} ν(x)P_t(x,y)f(y)`. -/
theorem source_ctmc_marginal_formula (C : SourceCtmcOriginalConstruction Ω E) (t : ℝ≥0) :
    (∀ y, C.chain.measure {ω | C.path ω t = y} =
      ∑' x, C.chain.initialLaw x * C.transitionKernel t x y) ∧
    C.chain.measure.map (fun ω => C.path ω t) =
      Measure.sum (fun y => (∑' x, C.chain.initialLaw x * C.transitionKernel t x y) •
        Measure.dirac y) ∧
    (∀ f : E → ℝ≥0∞, (∫⁻ ω, f (C.path ω t) ∂C.chain.measure) =
      ∑' x, ∑' y, C.chain.initialLaw x * C.transitionKernel t x y * f y) ∧
    (∀ f : E → ℝ, (∃ M, ∀ y, |f y| ≤ M) →
      Summable (fun p : E × E =>
        (C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2).toReal * f p.2) ∧
      (∫ ω, f (C.path ω t) ∂C.chain.measure) =
        ∑' p : E × E, (C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2).toReal * f p.2) := by
  let := C.chain.probability
  have hXm := C.path_measurable t
  have hm (s : ℝ≥0) (x : E) : MeasurableSet {ω | C.path ω s = x} :=
    (measurableSet_singleton x).preimage (C.path_measurable s)
  have hmarg (y : E) : C.chain.measure {ω | C.path ω t = y} =
      ∑' x, C.chain.initialLaw x * C.transitionKernel t x y := by
    rw [show (fun x => C.chain.initialLaw x * C.transitionKernel t x y) = fun x =>
      C.chain.measure ({ω | C.path ω 0 = x} ∩ {ω | C.path ω t = y}) from
      funext fun x => (C.joint_eq t x y).symm]
    rw [← measure_iUnion (f := fun x => {ω | C.path ω 0 = x} ∩ {ω | C.path ω t = y})
      (fun a b hab => Set.disjoint_left.2 fun ω ha hb =>
      hab (ha.1.symm.trans hb.1)) (fun x => (hm 0 x).inter (hm t y))]
    congr 1
    ext ω; simp
  have hmap : C.chain.measure.map (fun ω => C.path ω t) =
      Measure.sum (fun y => (∑' x, C.chain.initialLaw x * C.transitionKernel t x y) •
        Measure.dirac y) := by
    rw [← Measure.sum_smul_dirac (C.chain.measure.map (fun ω => C.path ω t))]
    congr 1; funext y
    rw [Measure.map_apply hXm (measurableSet_singleton y)]
    exact congrArg (· • Measure.dirac y) (hmarg y)
  have hsingle (y : E) : (C.chain.measure.map (fun ω => C.path ω t)) {y} =
      ∑' x, C.chain.initialLaw x * C.transitionKernel t x y := by
    rw [Measure.map_apply hXm (measurableSet_singleton y)]; exact hmarg y
  have htot : (∑' p : E × E, C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2) = 1 := by
    rw [tsum_prod', tsum_comm]
    simp_rw [← hmarg]
    rw [← measure_iUnion (f := fun y => {ω | C.path ω t = y}) (fun a b hab => Set.disjoint_left.2 fun ω ha hb => hab (ha.symm.trans hb))
      (fun y => hm t y)]
    have : (⋃ y, {ω | C.path ω t = y}) = Set.univ := by ext ω; simp
    rw [this, measure_univ]
  refine ⟨hmarg, hmap, fun f => ?_, fun f hf => ?_⟩
  · rw [← lintegral_map (measurable_of_countable f) hXm, lintegral_countable']
    simp_rw [hsingle, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun x => tsum_congr fun y => mul_comm _ _
  · obtain ⟨M, hM⟩ := hf
    let a : E × E → ℝ := fun p => (C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2).toReal
    have hfin (p : E × E) : C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2 ≠ ∞ :=
      ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top
        (htot ▸ le_tsum (f := fun p : E × E =>
          C.chain.initialLaw p.1 * C.transitionKernel t p.1 p.2) p)
    have ha : Summable a := ENNReal.summable_toReal (by rw [htot]; exact ENNReal.one_ne_top)
    have hs : Summable (fun p : E × E => a p * f p.2) := by
      refine Summable.of_norm_bounded (g := fun p => a p * M) (ha.mul_right M) fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hM _) ENNReal.toReal_nonneg
    refine ⟨hs, ?_⟩
    have hint : Integrable f (C.chain.measure.map (fun ω => C.path ω t)) :=
      Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable M
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM y)
    rw [← integral_map hXm.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
      integral_countable hint]
    have hswap : (∑' p : E × E, a p * f p.2) = ∑' q : E × E, a (q.2, q.1) * f q.1 :=
      ((Equiv.prodComm E E).tsum_eq (fun p => a p * f p.2)).symm
    have hs' : Summable (fun q : E × E => a (q.2, q.1) * f q.1) :=
      (Equiv.prodComm E E).summable_iff.2 hs
    rw [hswap, hs'.tsum_prod' (fun y => hs'.prod_factor y)]
    apply tsum_congr; intro y
    rw [measureReal_def, hsingle, ENNReal.tsum_toReal_eq (fun x => hfin (x, y)), smul_eq_mul,
      ← tsum_mul_right]

end ProSto.Poisson
