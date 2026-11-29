import ProSto.Poisson.PoissonStatoFullSourceTheorem
import ProSto.Poisson.PoissonGammaCdfIntegrationByParts
import ProSto.Poisson.PoissonArrivalCountCdfDifference
import ProSto.Poisson.PoissonCountRestrictedOrderLaw
import ProSto.Poisson.PoissonCountOrderNormalization
import ProSto.Poisson.GammaConvolutionLaw
import ProSto.Poisson.PoissonFiniteWaitProductDensity
import ProSto.Poisson.OrderStatisticsUniformSimplexVolume
import ProSto.Poisson.PoissonArrivalVectorDensityTransport
import ProSto.Poisson.PoissonArrivalTriangularCoordinates
import ProSto.Poisson.PoissonArrivalConditionalDensityRatio
import ProSto.Poisson.PoissonArrivalSplitCoordinates
import ProSto.Poisson.PoissonArrivalSplitDensity
import ProSto.Poisson.PoissonCountArrivalCutEvent
import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonResidualPath
import ProSto.Poisson.BernoulliPoissonSourcePoissonObservationLaw

/-!
# Lemma `stato` (structure of jump times), clause by clause, `ch-poisson.tex` 768–819

The simple Poisson process of intensity `λ = rate > 0` started at `0` is the
course's counting process `N_t = sourcePoissonCount w t` of the jump times
`T_0 = 0`, `T_n = E_1 + ⋯ + E_n = sourcePoissonArrival w n`, with `(E_n)` iid
`Exp(λ)` on an arbitrary probability space (source index `E_{i+1}` is the Lean
index `E i`). Every endpoint concerns these actual random variables.

Indexing: nonempty vectors `(T_1,…,T_n)`, `n ≥ 1`, are written `Fin (n+1)` and
the Gamma statement for `T_n`, `n ≥ 1`, is written for `T_{n+1}`, `n : ℕ`.
`STU(n,[0,t]) = poissonUniformOrderStatisticLaw n t` (law of the sorted vector
of `n` iid uniforms on `[0,t]`, see `SourceUniformOrderStatistics`).
Conditioning on `T_{n+1} = t` is a regular conditional law (`condDistrib`),
identified almost everywhere for the law of `T_{n+1}`; conditioning on
`N_t = n` is elementary conditioning on a nonnull event (`t > 0`, or `n = 0`).
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson

/-- `ch-poisson.tex` 768–789, the full lemma `stato` (all five clauses) for the
actual simple Poisson process built on iid `Exp(λ)` waits. -/
theorem source_stato_lemma
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ n : ℕ, P.map (fun ω (i : Fin (n+1)) =>
      sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        volume.withDensity (poissonArrivalOrderedDensity rate n)) ∧
    (∀ n : ℕ,
      HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))
        (gammaMeasure ((n : ℝ)+1) rate) P ∧
      P.map (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) =
        volume.withDensity (fun x => ENNReal.ofReal
          (if 0 < x then poissonArrivalGammaDensity rate n x else 0))) ∧
    (∀ n : ℕ,
      (condDistrib (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1))
        (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) P
          =ᵐ[gammaMeasure ((n : ℝ)+1) rate] poissonUniformOrderKernel n) ∧
      ∀ t : ℝ, 0 < t → poissonUniformOrderKernel n t = poissonUniformOrderStatisticLaw n t) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t),
      HasLaw (fun ω => sourcePoissonCount (fun k => E k ω) t)
        (poissonMeasure ⟨rate*t, mul_nonneg hr.le ht⟩) P) ∧
    (∀ (n : ℕ) (t : ℝ), 0 ≤ t → (0 < t ∨ n = 0) →
      (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
        (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
          poissonUniformOrderStatisticLaw n t) ∧
    HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) 0) (Measure.dirac 0) P ∧
    (∀ n : ℕ, P {ω | sourcePoissonCount (fun k => E k ω) 0 = n+1} = 0) :=
  poisson_stato_full_source P E hE rate hr hlaw hind

/-- `ch-poisson.tex` 773–775, clause (i): for `n ≥ 1` (written `n+1`), the law of
`(T_1,…,T_n)` has density `λ^n e^{-λ t_n} 1_{0<t_1<⋯<t_n}`. -/
theorem source_stato_joint_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    P.map (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
      volume.withDensity (fun s : Fin (n+1) → ℝ => ENNReal.ofReal
        (rate^(n+1) * Real.exp (-(rate * s (Fin.last n))) *
          (if 0 < s 0 ∧ StrictMono s then 1 else 0))) := by
  rw [sourcePoisson_arrival_vector_has_ordered_density P E hE rate hr hlaw hind n]
  congr 1
  funext s
  rw [poissonArrivalOrderedDensity]
  split_ifs <;> simp

/-- `ch-poisson.tex` 776–779, clause (ii): for `n ≥ 1` (written `n+1`), `T_n` has
law `Gamma(n,λ)`, with density `λ^n/(n-1)! t^{n-1} e^{-λ t} 1_{0<t}`. -/
theorem source_stato_gamma_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))
        (gammaMeasure ((n : ℝ)+1) rate) P ∧
      P.map (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) =
        volume.withDensity (fun x => ENNReal.ofReal
          (rate^(n+1) / (n.factorial : ℝ) * x^n * Real.exp (-(rate*x)) *
            (if 0 < x then 1 else 0))) := by
  refine ⟨sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n, ?_⟩
  rw [sourcePoisson_arrival_has_printed_gamma_density P E rate hr hlaw hind n]
  congr 1
  funext x
  split_ifs <;> simp [poissonArrivalGammaDensity]

theorem source_gamma_strict_density_measurable (rate : ℝ) (n : ℕ) :
    Measurable (fun x : ℝ => ENNReal.ofReal
      (if 0 < x then poissonArrivalGammaDensity rate n x else 0)) := by
  apply Measurable.ennreal_ofReal
  exact Measurable.ite measurableSet_Ioi (by unfold poissonArrivalGammaDensity; fun_prop)
    measurable_const

/-- `ch-poisson.tex` 780–781, clause (iii): the regular conditional law of
`(T_1,…,T_n)` given `T_{n+1} = t` is `STU(n,[0,t])`, for almost every `t`
with respect to the actual law of `T_{n+1}`. -/
theorem source_stato_conditional_given_next
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    ∀ᵐ t ∂(P.map (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))),
      condDistrib (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1))
        (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) P t =
          poissonUniformOrderStatisticLaw n t := by
  have hc := sourcePoisson_arrival_conditional_order_law P E hE rate hr hlaw hind n
  rw [← (sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n).map_eq] at hc
  have hpos : ∀ᵐ t ∂(P.map (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))), 0 < t := by
    rw [sourcePoisson_arrival_has_printed_gamma_density P E rate hr hlaw hind n,
      ae_withDensity_iff (source_gamma_strict_density_measurable rate n)]
    filter_upwards with x hx
    by_contra h
    exact hx (by simp [h])
  filter_upwards [hc, hpos] with t h1 h2
  rw [h1, poissonUniformOrderKernel_apply_pos n t h2]

/-- `ch-poisson.tex` 782–783, clause (iv): `N_t ~ Poi(λ t)`, with atoms
`P(N_t = m) = e^{-λ t} (λ t)^m / m!`. -/
theorem source_stato_count_poisson
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (fun ω => sourcePoissonCount (fun k => E k ω) t)
        (poissonMeasure ⟨rate*t, mul_nonneg hr.le ht⟩) P ∧
      ∀ m : ℕ, (P {ω | sourcePoissonCount (fun i => E i ω) t = m}).toReal =
        Real.exp (-(rate*t)) * (rate*t)^m / (m.factorial : ℝ) :=
  ⟨sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t ht,
    sourcePoisson_count_atom_probability P E hE rate hr hlaw hind t ht⟩

theorem source_stato_count_event_nonnull
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : 0 < t ∨ n = 0) :
    P {ω | sourcePoissonCount (fun k => E k ω) t = n} ≠ 0 := by
  intro h0
  have h := sourcePoisson_count_atom_probability P E hE rate hr hlaw hind t ht n
  rw [h0, ENNReal.toReal_zero] at h
  have hpos : 0 < Real.exp (-(rate*t)) * (rate*t)^n / (n.factorial : ℝ) := by
    rcases hn with hn | hn
    · have : 0 < rate*t := mul_pos hr hn
      positivity
    · subst hn; simp [Real.exp_pos]
  linarith

/-- `ch-poisson.tex` 784–785, clause (v): conditionally on the (nonnull) event
`N_t = n`, `(T_1,…,T_n)` has law `STU(n,[0,t])` (for `t > 0`, or `n = 0`). -/
theorem source_stato_count_conditional
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : 0 < t ∨ n = 0) :
    P {ω | sourcePoissonCount (fun k => E k ω) t = n} ≠ 0 ∧
      (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
        (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
          poissonUniformOrderStatisticLaw n t :=
  ⟨source_stato_count_event_nonnull P E hE rate hr hlaw hind n t ht hn,
    sourcePoisson_count_conditional_order_law_nonnull P E hE rate hr hlaw hind n t ht hn⟩

/-- `ch-poisson.tex` 791–795. Simulation at a prescribed final time `t > 0`:
drawing `N_t ~ Poi(λ t)` and then, given `N_t = n`, an `STU(n,[0,t])` vector
reproduces the joint law of `N_t` and the jump times in `[0,t]`:
`P(N_t = n, (T_1,…,T_n) ∈ A) = Poi(λ t){n} · STU(n,[0,t])(A)`. -/
theorem source_stato_simulation_mixture
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    P ({ω | sourcePoissonCount (fun k => E k ω) t = n} ∩
        (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) ⁻¹' A) =
      poissonMeasure ⟨rate*t, mul_nonneg hr.le ht.le⟩ {n} *
        poissonUniformOrderStatisticLaw n t A := by
  have hN := sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t ht.le
  have hNm : Measurable (fun ω => sourcePoissonCount (fun k => E k ω) t) :=
    sourcePoissonCount_measurable_of_waits E hE t
  have hs : MeasurableSet {ω | sourcePoissonCount (fun k => E k ω) t = n} :=
    hNm (measurableSet_singleton n)
  have hX : Measurable (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) :=
    Measurable.of_eval fun i => (measurable_sourcePoissonArrival (i.val+1)).comp
      (measurable_pi_iff.mpr hE)
  have hc := sourcePoisson_count_conditional_order_law_nonnull P E hE rate hr hlaw hind n t
    ht.le (Or.inl ht)
  rw [← cond_mul_eq_inter hs _ P, ← Measure.map_apply hX hA, hc, mul_comm]
  congr 1
  rw [← hN.map_eq, Measure.map_apply hNm (measurableSet_singleton n)]
  rfl

/-! ## Proof steps 799–819 -/

/-- `ch-poisson.tex` 799–803, proof of (i). The increments
`(T_1, T_2-T_1, …, T_n-T_{n-1})` are the waits `(E_1,…,E_n)`; their law has
density `∏ λ e^{-λ s_i} 1_{s_i>0}`; the linear triangular map
`(s_i) ↦ (s_1, s_1+s_2, …)` is volume preserving (determinant one) and sends
the increments to `(T_1,…,T_n)`; the transported density is almost everywhere
the density of clause (i). -/
theorem source_stato_proof_triangular_change
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    (∀ ω (i : Fin (n+1)), sourcePoissonArrival (fun k => E k ω) (i.val+1) -
        sourcePoissonArrival (fun k => E k ω) i.val = E i ω) ∧
    P.map (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1) -
        sourcePoissonArrival (fun k => E k ω) i.val) =
      volume.withDensity (fun s : Fin (n+1) → ℝ =>
        ∏ i, ENNReal.ofReal (rate * Real.exp (-(rate * s i)) * (if 0 < s i then 1 else 0))) ∧
    (∀ (s : Fin (n+1) → ℝ) (i : Fin (n+1)),
        poissonArrivalTriangularEquiv (n+1) s i = ∑ j : Fin (n+1), if j ≤ i then s j else 0) ∧
    (poissonArrivalTriangularMatrix (n+1)).det = 1 ∧
    MeasurePreserving (poissonArrivalTriangularEquiv (n+1)) volume volume ∧
    (∀ ω, poissonArrivalTriangularEquiv (n+1) (fun i => E i ω) =
        fun i => sourcePoissonArrival (fun k => E k ω) (i.val+1)) ∧
    P.map (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
      volume.withDensity (fun t : Fin (n+1) → ℝ =>
        ∏ i, exponentialPDF rate ((poissonArrivalTriangularEquiv (n+1)).symm t i)) ∧
    (fun t : Fin (n+1) → ℝ =>
        ∏ i, exponentialPDF rate ((poissonArrivalTriangularEquiv (n+1)).symm t i)) =ᵐ[volume]
      poissonArrivalOrderedDensity rate n := by
  have hinc : ∀ ω (i : Fin (n+1)), sourcePoissonArrival (fun k => E k ω) (i.val+1) -
      sourcePoissonArrival (fun k => E k ω) i.val = E i ω := by
    intro ω i; rw [sourcePoissonArrival_succ]; ring
  refine ⟨hinc, ?_, poissonArrivalTriangularEquiv_apply (n+1),
    poissonArrivalTriangularMatrix_det (n+1), poissonArrivalTriangularEquiv_preserves_volume (n+1),
    ?_, sourcePoisson_arrival_vector_transported_density P E hE rate hr hlaw hind n,
    poisson_arrival_product_pdf_ordered rate hr n⟩
  · have hfun : (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1) -
        sourcePoissonArrival (fun k => E k ω) i.val) = fun ω (i : Fin (n+1)) => E i ω := by
      funext ω i; exact hinc ω i
    have hl : ∀ i : Fin (n+1), HasLaw (fun ω => E i ω) (expMeasure rate) P := fun i => hlaw i
    have hi : iIndepFun (fun (i : Fin (n+1)) ω => E i ω) P :=
      hind.precomp (fun a b h => Fin.val_injective h)
    rw [hfun, (hi.hasLaw_pi hl).map_eq, poisson_finite_wait_product_density rate hr (n+1)]
    apply withDensity_congr_ae
    have hnull : ∀ᵐ s : Fin (n+1) → ℝ ∂volume, ∀ i, s i ≠ 0 := by
      rw [ae_all_iff]
      intro i
      have h0 := Measure.pi_hyperplane (fun _ : Fin (n+1) => (volume : Measure ℝ)) i 0
      rw [← volume_pi] at h0
      exact measure_eq_zero_iff_ae_notMem.mp h0
    filter_upwards [hnull] with s hs
    apply Finset.prod_congr rfl
    intro i _
    rw [exponentialPDF_eq]
    congr 1
    rcases lt_or_gt_of_ne (hs i) with h | h
    · simp [not_le.mpr h, not_lt.mpr h.le]
    · simp [h.le, h]
  · intro ω
    funext i
    exact poissonArrivalTriangularEquiv_actual_prefix (n+1) (fun k => E k ω) i

/-- `ch-poisson.tex` 804–805, proof of (ii). Recurrence: `T_{n+1} = T_n + E_{n+1}`
with `T_n` independent of `E_{n+1}`, so `Gamma(n,λ) * Exp(λ) = Gamma(n+1,λ)`
propagates the law from `T_1 ~ Exp(λ) = Gamma(1,λ)`. Alternatively, by
integration of (i): integrating the joint density of `(T_1,…,T_{n+1})` over the
first `n` coordinates at `t_{n+1} = x > 0` gives the `Gamma(n+1,λ)` density. -/
theorem source_stato_proof_gamma
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ ω (n : ℕ), sourcePoissonArrival (fun k => E k ω) (n+1) =
        sourcePoissonArrival (fun k => E k ω) n + E n ω) ∧
    HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) 1) (gammaMeasure ((0 : ℕ) + 1 : ℝ) rate) P ∧
    (∀ n : ℕ, IndepFun (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) (E (n+1)) P) ∧
    (∀ n : ℕ, (gammaMeasure ((n : ℝ)+1) rate).conv (expMeasure rate) =
        gammaMeasure ((n : ℝ)+2) rate) ∧
    (∀ n : ℕ, HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))
        (gammaMeasure ((n : ℝ)+1) rate) P →
      HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) (n+2))
        (gammaMeasure ((n : ℝ)+2) rate) P) ∧
    (∀ (n : ℕ) (x : ℝ), 0 < x →
      ∫⁻ w : Fin n → ℝ, poissonArrivalOrderedDensity rate n
          (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w x) =
        ENNReal.ofReal (rate^(n+1) / (n.factorial : ℝ) * x^n * Real.exp (-(rate*x)))) := by
  have hsucc : ∀ ω (n : ℕ), sourcePoissonArrival (fun k => E k ω) (n+1) =
      sourcePoissonArrival (fun k => E k ω) n + E n ω :=
    fun ω n => sourcePoissonArrival_succ _ n
  have hindep : ∀ n : ℕ, IndepFun (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))
      (E (n+1)) P := by
    intro n
    have h := hind.indepFun_finsetSum_of_notMem hE (s := Finset.range (n+1)) (i := n+1)
      (by simp)
    have he : (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) =
        ∑ j ∈ Finset.range (n+1), E j := by
      funext ω; simp [sourcePoissonArrival, Finset.sum_apply]
    rw [he]; exact h
  refine ⟨hsucc, by simpa using sourcePoisson_arrival_gamma_law P E rate hr hlaw hind 0,
    hindep, fun n => gammaMeasure_conv_expMeasure n rate hr, ?_, ?_⟩
  · intro n hn
    have h := hasLaw_add_gamma_exp_of_independent P _ (E (n+1)) n rate hr hn (hlaw (n+1))
      (hindep n)
    have he : (fun ω => sourcePoissonArrival (fun k => E k ω) (n+2)) =
        (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) + E (n+1) := by
      funext ω; simp only [Pi.add_apply]; exact hsucc ω (n+1)
    rw [he]; exact h
  · intro n x hx
    have hint : (fun w : Fin n → ℝ => poissonArrivalOrderedDensity rate n
        (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w x)) =
        (poissonUniformSimplex n x).indicator
          (fun _ => ENNReal.ofReal (rate^(n+1) * Real.exp (-(rate*x)))) := by
      funext w
      rw [poissonArrivalOrderedDensity]
      by_cases hw : w ∈ poissonUniformSimplex n x
      · rw [if_pos ((poisson_arrival_snoc_cone n x w).mpr ⟨hx, hw⟩), Set.indicator_of_mem hw]
        simp
      · rw [if_neg (fun h => hw ((poisson_arrival_snoc_cone n x w).mp h).2),
          Set.indicator_of_notMem hw]
    rw [hint, lintegral_indicator_const (poissonUniformSimplex_measurable n x),
      orderStatisticsUniform_simplex_volume n x hx]
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [← ENNReal.ofReal_pow hx.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hf,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

/-- `ch-poisson.tex` 806–808, proof of (iii): the conditional density is the
ratio of the density of `(T_1,…,T_{n+1})` by that of `T_{n+1}`; written both
multiplicatively (all `t`) and as an actual ratio at `t > 0`, together with
the resulting conditional law. -/
theorem source_stato_proof_conditional_ratio
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    (∀ (t : ℝ) (w : Fin n → ℝ),
      ENNReal.ofReal (if 0 < t then poissonArrivalGammaDensity rate n t else 0) *
          poissonUniformOrderDensity n t w =
        poissonArrivalOrderedDensity rate n (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t)) ∧
    (∀ (t : ℝ) (w : Fin n → ℝ), 0 < t →
      poissonUniformOrderDensity n t w =
        poissonArrivalOrderedDensity rate n (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t) /
          ENNReal.ofReal (poissonArrivalGammaDensity rate n t)) ∧
    (∀ᵐ t ∂(P.map (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))),
      condDistrib (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1))
        (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) P t =
          poissonUniformOrderStatisticLaw n t) := by
  refine ⟨poisson_arrival_conditional_density_ratio rate hr n, ?_,
    source_stato_conditional_given_next P E hE rate hr hlaw hind n⟩
  intro t w ht
  have hg : 0 < poissonArrivalGammaDensity rate n t := by
    unfold poissonArrivalGammaDensity
    have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    positivity
  rw [← poisson_arrival_conditional_density_ratio rate hr n t w, if_pos ht,
    ENNReal.eq_div_iff (by simpa using hg) ENNReal.ofReal_ne_top]

/-- `ch-poisson.tex` 809–814, proof of (iv). Almost surely
`{N_t = n} = {T_n ≤ t < T_{n+1}} = {T_n ≤ t} \ {T_{n+1} ≤ t}`, hence
`P(N_t = n) = P(T_n ≤ t) - P(T_{n+1} ≤ t)`; and for `n ≥ 1` (written `n+1`),
integration by parts in (ii) gives
`P(T_{n+1} ≤ t) = -(λ t)^n/n! e^{-λ t} + P(T_n ≤ t)`. -/
theorem source_stato_proof_count_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ n : ℕ, {ω | sourcePoissonCount (fun k => E k ω) t = n} =ᵐ[P]
      {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t ∧
        t < sourcePoissonArrival (fun k => E k ω) (n+1)}) ∧
    (∀ n : ℕ, {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t ∧
        t < sourcePoissonArrival (fun k => E k ω) (n+1)} =
      {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t} \
        {ω | sourcePoissonArrival (fun k => E k ω) (n+1) ≤ t}) ∧
    (∀ n : ℕ, (P {ω | sourcePoissonCount (fun k => E k ω) t = n}).toReal =
      (P {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t}).toReal -
        (P {ω | sourcePoissonArrival (fun k => E k ω) (n+1) ≤ t}).toReal) ∧
    (∀ n : ℕ, (P {ω | sourcePoissonArrival (fun k => E k ω) (n+2) ≤ t}).toReal =
      -((rate*t)^(n+1) / ((n+1).factorial : ℝ) * Real.exp (-(rate*t))) +
        (P {ω | sourcePoissonArrival (fun k => E k ω) (n+1) ≤ t}).toReal) := by
  have hT : ∀ n, Measurable (fun ω => sourcePoissonArrival (fun k => E k ω) n) :=
    fun n => (measurable_sourcePoissonArrival n).comp (measurable_pi_iff.mpr hE)
  have hevent : ∀ n : ℕ, {ω | sourcePoissonCount (fun k => E k ω) t = n} =ᵐ[P]
      {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t ∧
        t < sourcePoissonArrival (fun k => E k ω) (n+1)} := by
    intro n
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
    exact propext (sourcePoissonCount_eq_iff_bracket _ t ht hω.1 hω.2 n)
  have hdiff : ∀ n : ℕ, {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t ∧
      t < sourcePoissonArrival (fun k => E k ω) (n+1)} =
      {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t} \
        {ω | sourcePoissonArrival (fun k => E k ω) (n+1) ≤ t} := by
    intro n; ext ω; simp
  have hmass : ∀ n : ℕ, (P {ω | sourcePoissonArrival (fun k => E k ω) (n+1) ≤ t}).toReal =
      cdf (gammaMeasure ((n : ℝ)+1) rate) t := by
    intro n
    have hG := sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n
    let := isProbabilityMeasure_gammaMeasure (by positivity : 0 < (n : ℝ)+1) hr
    have hm : P {ω | sourcePoissonArrival (fun k => E k ω) (n+1) ≤ t} =
        gammaMeasure ((n : ℝ)+1) rate (Iic t) := by
      rw [← hG.map_eq, Measure.map_apply_of_aemeasurable hG.aemeasurable measurableSet_Iic]
      rfl
    exact (congrArg ENNReal.toReal hm).trans (cdf_eq_real _ _).symm
  refine ⟨hevent, hdiff, ?_, ?_⟩
  · intro n
    let A : Set Ω := {ω | sourcePoissonArrival (fun k => E k ω) n ≤ t}
    let B : Set Ω := {ω | sourcePoissonArrival (fun k => E k ω) (n+1) ≤ t}
    have hA : MeasurableSet A := measurableSet_le (hT _) measurable_const
    have hB : MeasurableSet B := measurableSet_le (hT _) measurable_const
    have hinter : A ∩ B =ᵐ[P] B := by
      filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
      apply propext
      constructor
      · exact fun h => h.2
      · intro h
        have hm := (sourcePoissonArrival_strictMono (fun i => E i ω) hw.1).monotone
          (show n ≤ n+1 by omega)
        exact ⟨hm.trans h, h⟩
    rw [measure_congr (hevent n), hdiff n]
    have hset : A \ B = A \ (A ∩ B) := by ext ω; simp
    change (P (A \ B)).toReal = (P A).toReal - (P B).toReal
    rw [hset]
    change P.real (A \ (A ∩ B)) = _
    rw [measureReal_sdiff (Set.inter_subset_left) (hA.inter hB)]
    change (P A).toReal - (P (A ∩ B)).toReal = _
    rw [measure_congr hinter]
  · intro n
    have h1 := hmass n
    have h2 := hmass (n+1)
    have hc := poisson_gamma_cdf_successor rate hr n t ht
    have he : (((n+1 : ℕ) : ℝ)+1) = (n : ℝ)+2 := by push_cast; ring
    rw [he] at h2
    rw [show n+1+1 = n+2 by omega] at h2
    rw [h1, h2, hc]
    ring

/-- `ch-poisson.tex` 815–819, proof of (v). For `t > 0`, almost surely
`{N_t = n}` is the event `{t < T_{n+1}, T_1,…,T_n < t}` on the random vector
`(T_{n+1}, (T_1,…,T_n))`, whose joint density comes from (i); restricting to
this event gives `e^{-λ t} λ^n` times Lebesgue measure on the simplex
`{0<t_1<⋯<t_n<t}`; dividing by `P(N_t = n) = e^{-λ t}(λ t)^n/n!` from (iv)
gives the density `n!/t^n` of `STU(n,[0,t])`, i.e. the conditional law. -/
theorem source_stato_proof_count_conditional
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ({ω | sourcePoissonCount (fun k => E k ω) t = n} =ᵐ[P]
      (fun ω => (sourcePoissonArrival (fun k => E k ω) (n+1),
        fun i : Fin n => sourcePoissonArrival (fun k => E k ω) (i.val+1))) ⁻¹'
          poissonCountArrivalCut n t) ∧
    (∀ p : ℝ × (Fin n → ℝ), p ∈ poissonCountArrivalCut n t ↔ t < p.1 ∧ ∀ i, p.2 i < t) ∧
    P.map (fun ω => (sourcePoissonArrival (fun k => E k ω) (n+1),
      fun i : Fin n => sourcePoissonArrival (fun k => E k ω) (i.val+1))) =
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity
        (fun p => ENNReal.ofReal (if 0 < p.1 then poissonArrivalGammaDensity rate n p.1 else 0) *
          poissonUniformOrderDensity n p.1 p.2) ∧
    (P.restrict {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
      (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        (ENNReal.ofReal (Real.exp (-rate*t)) * ENNReal.ofReal (rate^n)) •
          volume.restrict (poissonUniformSimplex n t) ∧
    (P {ω | sourcePoissonCount (fun i => E i ω) t = n}).toReal =
      Real.exp (-(rate*t)) * (rate*t)^n / (n.factorial : ℝ) ∧
    (ENNReal.ofReal (Real.exp (-(rate*t)) * (rate*t)^n / (n.factorial : ℝ)))⁻¹ *
      (ENNReal.ofReal (Real.exp (-rate*t)) * ENNReal.ofReal (rate^n)) =
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ n ∧
    (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
      (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        poissonUniformOrderStatisticLaw n t :=
  ⟨sourcePoisson_count_event_arrival_cut P E rate hr hlaw hind n t ht.le,
    fun _ => Iff.rfl,
    sourcePoisson_arrival_split_density P E hE rate hr hlaw hind n,
    sourcePoisson_count_restricted_order_law P E hE rate hr hlaw hind n t ht,
    sourcePoisson_count_atom_probability P E hE rate hr hlaw hind t ht.le n,
    poisson_count_order_normalization rate t hr ht n,
    sourcePoisson_count_conditional_order_law P E hE rate hr hlaw hind n t ht⟩

end ProSto.Poisson
