import ProSto.Poisson.SourceImmigrationDeathClocks
import ProSto.Poisson.SourceImmigrationDeathGenerator
import ProSto.Poisson.PoissonCountConditionalOrderLaw
import ProSto.Poisson.BernoulliPoissonSourceBinomialSum
import ProSto.Poisson.ExponentialMeasureMemoryless
import ProSto.Poisson.PoissonCountArrivalCutEvent

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
/-! ch-poisson.tex 2169–2186: the M/M/∞ (immigration–death) queue.

For the actual atom model of lines 2123–2127 (initial atoms with survival
times `V_k ~ Exp(μ)`, arrival waits `E_j ~ Exp(λ)`, lifetimes `L_j ~ Exp(μ)`,
all independent; random initial number `N0` with arbitrary law), with
`X_t` = number of atoms present at time `t`:

* `Loi(X_t | X_0 = n) = Bin(n, e^{-μt}) * Poi(λ(1-e^{-μt})/μ)` for `t ≥ 0`
  (survivors among the `n` initial atoms, plus the immigrants still alive,
  which are Poisson by the uniform order-statistics property of the arrivals
  and Poisson thinning);
* these laws converge (weights at every `m ∈ ℕ`) to `Poi(λ/μ)` as `t → ∞`;
* `Poi(λ/μ)` is invariant for `Q` (`∑_n π(n) Q(n,m) = 0`);
* if `X_0 ~ Poi(λ/μ)` then `X_t ~ Poi(λ/μ)` for every `t ≥ 0`.

The transition law is the one of the atom process; its identification with
the transition function of the jump-construction chain is not proved here. -/

noncomputable section
namespace ProSto.Poisson

/-- Poisson thinning of a binomial: `∑_n Poi(r)(n) Bin(n,p)(m) = Poi(rp)(m)`. -/
theorem thin_hasSum (r p : ℝ) (m : ℕ) :
    HasSum (fun n : ℕ => (exp (-r) * r ^ n / n.factorial) *
      ((n.choose m) * p ^ m * (1 - p) ^ (n - m)))
      (exp (-(r * p)) * (r * p) ^ m / m.factorial) := by
  set f := fun n : ℕ => (exp (-r) * r ^ n / n.factorial) *
      ((n.choose m) * p ^ m * (1 - p) ^ (n - m))
  have hzero : ∑ i ∈ Finset.range m, f i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]
  rw [← hasSum_nat_add_iff' m, hzero, sub_zero]
  have hs := (NormedSpace.expSeries_div_hasSum_exp (r * (1 - p))).mul_left
    (exp (-r) * (r * p) ^ m / m.factorial)
  convert hs using 1
  · funext k
    simp only [f, Nat.add_sub_cancel]
    have hc : ((k + m).choose m : ℝ) = (k + m).factorial / (k.factorial * m.factorial) := by
      rw [eq_div_iff (by positivity)]
      have := Nat.add_choose_mul_factorial_mul_factorial k m
      exact_mod_cast (by rw [← this]; ring : ((k+m).choose m * (k.factorial * m.factorial) : ℕ) = _)
    rw [hc, mul_pow r (1 - p) k, pow_add]
    field_simp
    rw [mul_pow r p m]; ring
  · rw [← exp_eq_exp_ℝ]
    rw [mul_comm (exp (-r) * (r * p) ^ m / m.factorial), ← mul_div_assoc, ← mul_assoc, ← exp_add]
    congr 3; ring


theorem map_indicator_bernoulli {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z)
    [IsProbabilityMeasure ρ] {B : Set Z} (hB : MeasurableSet B) (p : I)
    (hp : ρ B = ENNReal.ofReal p) :
    ρ.map (B.indicator (fun _ => (1 : ℕ))) = Ber(1, 0, p) := by
  classical
  have hm : Measurable (B.indicator (fun _ => (1 : ℕ))) :=
    measurable_const.indicator hB
  have hpB : ρ B = (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [hp, ENNReal.ofReal]; congr 1; exact Real.toNNReal_of_nonneg p.2.1
  have hpC : ρ Bᶜ = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub hB, hpB]
    have h1 : ((unitInterval.toNNReal p : ℝ≥0∞)) + (unitInterval.toNNReal (σ p) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add]
      have : unitInterval.toNNReal p + unitInterval.toNNReal (σ p) = 1 := by
        apply NNReal.eq
        rw [NNReal.coe_add]
        change (p : ℝ) + ((σ p : I) : ℝ) = 1
        rw [unitInterval.coe_symm_eq]; ring
      rw [this]; rfl
    rw [← h1, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
  apply eq_bernoulliMeasure
  · intro s hs h1 h0
    rw [Measure.map_apply hm hs]
    have : (B.indicator (fun _ => (1 : ℕ))) ⁻¹' s = univ := by
      ext z; by_cases hz : z ∈ B <;> simp [hz, h1, h0]
    rw [this, measure_univ]
  · intro s hs h1 h0
    rw [Measure.map_apply hm hs]
    have : (B.indicator (fun _ => (1 : ℕ))) ⁻¹' s = B := by
      ext z; by_cases hz : z ∈ B <;> simp [hz, h1, h0]
    rw [this, hpB]
  · intro s hs h1 h0
    rw [Measure.map_apply hm hs]
    have : (B.indicator (fun _ => (1 : ℕ))) ⁻¹' s = Bᶜ := by
      ext z; by_cases hz : z ∈ B <;> simp [hz, h1, h0]
    rw [this, hpC]
  · intro s hs h1 h0
    rw [Measure.map_apply hm hs]
    have : (B.indicator (fun _ => (1 : ℕ))) ⁻¹' s = ∅ := by
      ext z; by_cases hz : z ∈ B <;> simp [hz, h1, h0]
    rw [this, measure_empty]

theorem integral_exp_decay (mu t : ℝ) (hm : 0 < mu) (_ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, exp (-(mu * (t - u))) = (1 - exp (-(mu * t))) / mu := by
  have hd : ∀ u ∈ uIcc (0:ℝ) t, HasDerivAt (fun u => exp (-(mu * (t - u))) / mu)
      (exp (-(mu * (t - u)))) u := by
    intro u _
    have h1 : HasDerivAt (fun u => -(mu * (t - u))) mu u := by
      have := ((hasDerivAt_id u).const_mul mu).sub_const (mu * t)
      convert this using 1
      · funext y; simp; ring
      · simp
    have := (h1.exp).div_const mu
    convert this using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

/-- `{z | t < z.1 + z.2}`: an atom arrived at uniform time `z.1` with
lifetime `z.2` is still present at time `t`. -/
def mmAliveSet (t : ℝ) : Set (ℝ × ℝ) := {z | t < z.1 + z.2}

theorem mmAliveSet_measurable (t : ℝ) : MeasurableSet (mmAliveSet t) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem alive_prob (t mu : ℝ) (ht : 0 < t) (hm : 0 < mu) :
    haveI : Fact (0 < t) := ⟨ht⟩
    ((poissonUniformIntervalLaw t).prod (expMeasure mu)) (mmAliveSet t) =
      ENNReal.ofReal ((1 - exp (-(mu * t))) / (mu * t)) := by
  have : Fact (0 < t) := ⟨ht⟩
  have := isProbabilityMeasure_expMeasure hm
  rw [Measure.prod_apply (mmAliveSet_measurable t)]
  have hsl : ∀ u : ℝ, Prod.mk u ⁻¹' mmAliveSet t = Ioi (t - u) := by
    intro u; ext l; simp [mmAliveSet]; constructor <;> intro h <;> linarith
  simp_rw [hsl]
  rw [poissonUniformIntervalLaw, ProbabilityTheory.cond, lintegral_smul_measure]
  have hcongr : ∫⁻ u in Ioo 0 t, expMeasure mu (Ioi (t - u)) =
      ∫⁻ u in Ioo 0 t, ENNReal.ofReal (exp (-(mu * (t - u)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    rw [ExponentialMeasureMemoryless.expMeasure_tail_formula mu hm (t - u) (by linarith [hu.2])]
    congr 2; ring
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le ht.le,
      integral_exp_decay mu t hm ht.le, Real.volume_Ioo, sub_zero]
    rw [smul_eq_mul, ← ENNReal.ofReal_inv_of_pos ht,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  · exact (by fun_prop : Continuous fun u => exp (-(mu * (t - u)))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · exact ae_of_all _ fun u => (exp_pos _).le

/-- The thinning probability `p = (1 - e^{-μt})/(μt)` as an element of `[0,1]`. -/
def mmThinProb (mu t : ℝ) : I :=
  ⟨max 0 (min 1 ((1 - exp (-(mu * t))) / (mu * t))), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

theorem mmThinProb_val (mu t : ℝ) (hm : 0 < mu) (ht : 0 < t) :
    (mmThinProb mu t : ℝ) = (1 - exp (-(mu * t))) / (mu * t) := by
  have hx : 0 < mu * t := by positivity
  have h1 : 0 ≤ (1 - exp (-(mu * t))) / (mu * t) :=
    div_nonneg (by linarith [exp_le_one_iff.2 (neg_nonpos.2 hx.le)]) hx.le
  have h2 : (1 - exp (-(mu * t))) / (mu * t) ≤ 1 := by
    rw [div_le_one hx]; linarith [add_one_le_exp (-(mu * t))]
  simp [mmThinProb, min_eq_right h2, max_eq_right h1]

theorem cube_count_law (n : ℕ) (t mu : ℝ) (ht : 0 < t) (hm : 0 < mu) (m : ℕ) :
    ∫⁻ w, (Measure.pi fun _ : Fin n => expMeasure mu)
        {l | (Finset.univ.filter fun i => t < w i + l i).card = m}
      ∂(Measure.pi fun _ : Fin n => poissonUniformIntervalLaw t) =
      Bin(n, mmThinProb mu t) {m} := by
  classical
  have : Fact (0 < t) := ⟨ht⟩
  have := isProbabilityMeasure_expMeasure hm
  set U := poissonUniformIntervalLaw t
  set X := expMeasure mu
  have hcard : ∀ (q : (Fin n → ℝ) × (Fin n → ℝ)),
      (Finset.univ.filter fun i => t < q.1 i + q.2 i).card =
        ∑ i, (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (q.1 i, q.2 i) := by
    intro q
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t < q.1 i + q.2 i <;> simp [Set.indicator, mmAliveSet, h]
  set A : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {q | (Finset.univ.filter fun i => t < q.1 i + q.2 i).card = m}
  have hYm : ∀ i : Fin n, Measurable (fun f : Fin n → ℝ × ℝ =>
      (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (f i)) := fun i =>
    (measurable_const.indicator (mmAliveSet_measurable t)).comp (measurable_pi_apply i)
  have hSm : Measurable (fun f : Fin n → ℝ × ℝ =>
      ∑ i, (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (f i)) :=
    Finset.measurable_sum _ fun i _ => hYm i
  have hA : MeasurableSet A := by
    have hm' : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i, (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (q.1 i, q.2 i)) :=
      Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator (mmAliveSet_measurable t)).comp
          (((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
    have : A = (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i, (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (q.1 i, q.2 i)) ⁻¹' {m} := by
      ext q; simp [A, hcard q]
    rw [this]; exact hm' (measurableSet_singleton m)
  have step1 : ∫⁻ w, (Measure.pi fun _ : Fin n => X)
        {l | (Finset.univ.filter fun i => t < w i + l i).card = m}
      ∂(Measure.pi fun _ : Fin n => U) =
      ((Measure.pi fun _ : Fin n => U).prod (Measure.pi fun _ : Fin n => X)) A :=
    (Measure.prod_apply hA).symm
  rw [step1, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => U) (fun _ => X)).map_eq, Measure.map_apply (MeasurableEquiv.measurable _) hA]
  have hpre : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ⁻¹' A =
      (fun f : Fin n → ℝ × ℝ => ∑ i, (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (f i)) ⁻¹' {m} := by
    ext f
    simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Set.mem_singleton_iff, hcard]
    rfl
  rw [hpre]
  have hlaw : HasLaw (fun f : Fin n → ℝ × ℝ => ∑ i, (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (f i))
      (Bin(Fintype.card (Fin n), mmThinProb mu t)) (Measure.pi fun _ : Fin n => U.prod X) := by
    refine sourceIidBernoulli_sum_hasLaw _ (fun (i : Fin n) (f : Fin n → ℝ × ℝ) => (mmAliveSet t).indicator (fun _ => (1 : ℕ)) (f i))
      hYm (mmThinProb mu t) (fun i => ?_) ?_
    · refine ⟨(hYm i).aemeasurable, ?_⟩
      have hc := Measure.map_map (μ := Measure.pi fun _ : Fin n => U.prod X)
        (measurable_const.indicator (mmAliveSet_measurable t) : Measurable
          ((mmAliveSet t).indicator (fun _ => (1 : ℕ))))
        (measurable_pi_apply i)
      rw [Function.comp_def] at hc
      rw [← hc, (measurePreserving_eval (fun _ : Fin n => U.prod X) i).map_eq]
      exact map_indicator_bernoulli _ (mmAliveSet_measurable t) _
        (by rw [alive_prob t mu ht hm, mmThinProb_val mu t hm ht])
    · exact iIndepFun_pi (X := fun _ z => (mmAliveSet t).indicator (fun _ => (1 : ℕ)) z)
        (fun i => (measurable_const.indicator (mmAliveSet_measurable t)).aemeasurable)
  rw [← Measure.map_apply hSm (measurableSet_singleton m), hlaw.map_eq, Fintype.card_fin]

/-- The survival probability of the given arrival times, as a function of the
arrival vector `w`: `g(w) = ℙ(#{i : t < w_i + L_i} = m)` for iid `L_i ~ Exp(μ)`. -/
def mmAliveCountProb (n : ℕ) (t mu : ℝ) (m : ℕ) (w : Fin n → ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n => expMeasure mu)
    {l | (Finset.univ.filter fun i => t < w i + l i).card = m}

theorem mmAliveCount_set_measurable (n : ℕ) (t : ℝ) (m : ℕ) :
    MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) |
      (Finset.univ.filter fun i => t < q.1 i + q.2 i).card = m} := by
  classical
  have hm' : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      (Finset.univ.filter fun i => t < q.1 i + q.2 i).card) := by
    simp_rw [Finset.card_filter]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const (by fun_prop)
  exact hm' (measurableSet_singleton m)

theorem mmAliveCountProb_measurable (n : ℕ) (t mu : ℝ) (hm : 0 < mu) (m : ℕ) :
    Measurable (mmAliveCountProb n t mu m) := by
  have := isProbabilityMeasure_expMeasure hm
  exact measurable_measure_prodMk_left (mmAliveCount_set_measurable n t m)

theorem mmAliveCountProb_perm (n : ℕ) (t mu : ℝ) (hm : 0 < mu) (m : ℕ) (e : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) : mmAliveCountProb n t mu m (w ∘ e) = mmAliveCountProb n t mu m w := by
  classical
  have := isProbabilityMeasure_expMeasure hm
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => expMeasure mu) e
  unfold mmAliveCountProb
  have hS : MeasurableSet {l : Fin n → ℝ | (Finset.univ.filter fun i => t < w i + l i).card = m} :=
    measurable_prodMk_left (mmAliveCount_set_measurable n t m)
  rw [← hmp.measure_preimage hS.nullMeasurableSet]
  congr 1
  ext l
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Finset.card_filter]
  conv_rhs => rw [← Equiv.sum_comp e]
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

theorem sorted_lintegral (n : ℕ) (t : ℝ) (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g)
    (hsym : ∀ (e : Equiv.Perm (Fin n)) w, g (w ∘ e) = g w) :
    ∫⁻ w, g w ∂(poissonUniformOrderStatisticLaw n t) =
      ∫⁻ w, g w ∂(Measure.pi fun _ : Fin n => poissonUniformIntervalLaw t) := by
  rw [poissonUniformOrderStatisticLaw, lintegral_map hg (poissonUniformSort_measurable n)]
  congr 1; funext w
  exact hsym _ w

/-! ### The immigrants still present at time `t` -/

/-- Number of arrived atoms (arrival `S_j = E_0 + ⋯ + E_j`, lifetime `L_j`)
still present at time `t`: the second summand of `immigrationCount`. -/
def mmImmigrants {Ω : Type*} (E L : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  Set.ncard {j : ℕ | immigrationArrival E j ω ≤ t ∧ t < immigrationArrival E j ω + L j ω}

/-- Finite-count version: among the `N_t` arrivals before `t`, those still present. -/
def mmImmigrantsAux {Ω : Type*} (E L : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  ((Finset.range (sourcePoissonCount (fun k => E k ω) t)).filter
    (fun j => t < sourcePoissonArrival (fun k => E k ω) (j + 1) + L j ω)).card

theorem card_filter_range_eq_fin (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = (Finset.univ.filter fun i : Fin n => p i).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact (Fin.sum_univ_eq_sum_range (fun j => if p j then 1 else 0) n).symm

theorem mmImmigrants_eq_aux {Ω : Type*} (E L : ℕ → Ω → ℝ) (t : ℝ) (ht : 0 ≤ t) (ω : Ω)
    (hp : ∀ i, 0 < E i ω) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival (fun k => E k ω) n) :
    mmImmigrants E L t ω = mmImmigrantsAux E L t ω := by
  classical
  set w := fun k => E k ω
  set n := sourcePoissonCount w t
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu n).1 rfl
  have hmono := sourcePoissonArrival_strictMono w hp
  have hset : {j : ℕ | immigrationArrival E j ω ≤ t ∧ t < immigrationArrival E j ω + L j ω} =
      ↑((Finset.range n).filter (fun j => t < sourcePoissonArrival w (j + 1) + L j ω)) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    have harr : immigrationArrival E j ω = sourcePoissonArrival w (j + 1) := rfl
    rw [harr]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hj
      have : sourcePoissonArrival w (n + 1) ≤ sourcePoissonArrival w (j + 1) :=
        hmono.monotone (by omega)
      linarith [hb.2]
    · rintro ⟨h1, h2⟩
      exact ⟨(hmono.monotone (show j + 1 ≤ n by omega)).trans hb.1, h2⟩
  unfold mmImmigrants mmImmigrantsAux
  rw [hset, Set.ncard_coe_finset]

theorem mmRangeCount_measurable {Ω : Type*} [MeasurableSpace Ω] (E L : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (hL : ∀ i, Measurable (L i)) (t : ℝ) (n : ℕ) :
    Measurable (fun ω => ((Finset.range n).filter
      (fun j => t < sourcePoissonArrival (fun k => E k ω) (j + 1) + L j ω)).card) := by
  classical
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_lt measurable_const (Measurable.add ?_ (hL j))
  exact (measurable_sourcePoissonArrival (j + 1)).comp (Measurable.of_eval hE)

theorem mmImmigrantsAux_measurable {Ω : Type*} [MeasurableSpace Ω] (E L : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (hL : ∀ i, Measurable (L i)) (t : ℝ) :
    Measurable (mmImmigrantsAux E L t) := by
  have hG : Measurable (fun q : Ω × ℕ => ((Finset.range q.2).filter
      (fun j => t < sourcePoissonArrival (fun k => E k q.1) (j + 1) + L j q.1)).card) :=
    measurable_from_prod_countable_left (fun n => mmRangeCount_measurable E L hE hL t n)
  have hN : Measurable (fun ω => sourcePoissonCount (fun k => E k ω) t) :=
    (measurable_sourcePoissonCount t).comp (Measurable.of_eval hE)
  have h := hG.comp (measurable_id.prodMk hN)
  unfold mmImmigrantsAux
  exact h

section Joint
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem mmImmigrants_joint (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (E L : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hL : ∀ i, Measurable (L i))
    (hElaw : ∀ i, HasLaw (E i) (expMeasure lam) P) (hLlaw : ∀ i, HasLaw (L i) (expMeasure mu) P)
    (hEind : iIndepFun E P) (hLind : iIndepFun L P)
    (hEL : IndepFun (fun ω k => E k ω) (fun ω k => L k ω) P)
    (t : ℝ) (ht : 0 < t) (n m : ℕ) :
    P ({ω | sourcePoissonCount (fun k => E k ω) t = n} ∩ {ω | mmImmigrantsAux E L t ω = m}) =
      P {ω | sourcePoissonCount (fun k => E k ω) t = n} * Bin(n, mmThinProb mu t) {m} := by
  classical
  have : Fact (0 < t) := ⟨ht⟩
  have := isProbabilityMeasure_expMeasure hm
  set s := {ω | sourcePoissonCount (fun k => E k ω) t = n}
  let Y : Ω → (ℕ → ℝ) := fun ω k => E k ω
  let Z : Ω → (Fin n → ℝ) := fun ω i => L i ω
  have hYm : Measurable Y := Measurable.of_eval hE
  have hZm : Measurable Z := Measurable.of_eval fun i => hL i
  have hYZ : IndepFun Y Z P := hEL.comp measurable_id (Measurable.of_eval fun i => measurable_pi_apply _)
  have hZlaw : P.map Z = Measure.pi (fun _ : Fin n => expMeasure mu) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (μ := P) (f := fun (i : Fin n) => L i)
      (fun i => (hL i).aemeasurable)).1 (hLind.precomp Fin.val_injective)
    rw [show Z = fun ω (i : Fin n) => L (i : ℕ) ω from rfl, h]
    congr 1; funext i; exact (hLlaw i).map_eq
  let Nf : (ℕ → ℝ) → ℕ := fun y => sourcePoissonCount y t
  let Sf : (ℕ → ℝ) → (Fin n → ℝ) := fun y i => sourcePoissonArrival y (i.val + 1)
  have hNf : Measurable Nf := measurable_sourcePoissonCount t
  have hSf : Measurable Sf := Measurable.of_eval fun i => measurable_sourcePoissonArrival _
  set A := {q : (Fin n → ℝ) × (Fin n → ℝ) |
      (Finset.univ.filter fun i => t < q.1 i + q.2 i).card = m}
  have hA : MeasurableSet A := mmAliveCount_set_measurable n t m
  set C := {q : (ℕ → ℝ) × (Fin n → ℝ) | Nf q.1 = n ∧ (Sf q.1, q.2) ∈ A}
  have hC : MeasurableSet C :=
    (hNf.comp measurable_fst (measurableSet_singleton n)).inter
      (hA.preimage ((hSf.comp measurable_fst).prodMk measurable_snd))
  have hev : s ∩ {ω | mmImmigrantsAux E L t ω = m} = (fun ω => (Y ω, Z ω)) ⁻¹' C := by
    ext ω
    simp only [s, C, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      unfold mmImmigrantsAux at h2
      rw [h1, card_filter_range_eq_fin] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      change sourcePoissonCount (fun k => E k ω) t = n at h1
      refine ⟨h1, ?_⟩
      unfold mmImmigrantsAux
      rw [h1, card_filter_range_eq_fin]
      exact h2
  have hprod : P.map (fun ω => (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hZm.aemeasurable).1 hYZ
  let g := mmAliveCountProb n t mu m
  have hg : Measurable g := mmAliveCountProb_measurable n t mu hm m
  have hslice : ∀ y, (P.map Z) (Prod.mk y ⁻¹' C) =
      {y | Nf y = n}.indicator (fun y => g (Sf y)) y := by
    intro y
    by_cases hy : Nf y = n
    · rw [Set.indicator_of_mem (show y ∈ {y | Nf y = n} from hy), hZlaw]
      congr 1
      ext l; simp [C, A, hy]
    · rw [Set.indicator_of_notMem (show y ∉ {y | Nf y = n} from hy)]
      have : Prod.mk y ⁻¹' C = ∅ := by ext l; simp [C, hy]
      rw [this, measure_empty]
  have hind_meas : Measurable ({y | Nf y = n}.indicator (fun y => g (Sf y))) :=
    (hg.comp hSf).indicator (hNf (measurableSet_singleton n))
  rw [hev, ← Measure.map_apply (hYm.prodMk hZm) hC, hprod, Measure.prod_apply hC]
  simp_rw [hslice]
  rw [lintegral_map hind_meas hYm]
  have hpre : (fun ω => {y | Nf y = n}.indicator (fun y => g (Sf y)) (Y ω)) =
      s.indicator (fun ω => g (Sf (Y ω))) := by
    funext ω
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show Y ω ∈ {y | Nf y = n} from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show Y ω ∉ {y | Nf y = n} from h)]
  have hs : MeasurableSet s := hNf.comp hYm (measurableSet_singleton n)
  rw [hpre, lintegral_indicator hs]
  have hS : Measurable (fun ω => Sf (Y ω)) := hSf.comp hYm
  rw [← lintegral_map hg hS]
  -- the restricted arrival law is `P s` times the sorted-uniform law
  have hPs0 : P s ≠ 0 := by
    have h := sourcePoisson_count_atom_probability P E hE lam hl hElaw hEind t ht.le n
    intro h0
    rw [h0, ENNReal.toReal_zero] at h
    have : 0 < Real.exp (-(lam * t)) * (lam * t) ^ n / (n.factorial : ℝ) := by positivity
    linarith
  have hcond := sourcePoisson_count_conditional_order_law P E hE lam hl hElaw hEind n t ht
  have hrest : (P.restrict s).map (fun ω => Sf (Y ω)) =
      P s • poissonUniformOrderStatisticLaw n t := by
    rw [← hcond, ProbabilityTheory.cond, Measure.map_smul, smul_smul,
      ENNReal.mul_inv_cancel hPs0 (measure_ne_top P s), one_smul]
    exact hS.aemeasurable
  rw [hrest, lintegral_smul_measure, sorted_lintegral n t g hg
    (fun e w => mmAliveCountProb_perm n t mu hm m e w)]
  rw [show (∫⁻ w, g w ∂Measure.pi fun _ : Fin n => poissonUniformIntervalLaw t) =
    Bin(n, mmThinProb mu t) {m} from cube_count_law n t mu ht hm m]
  rfl

/-- The Poisson parameter `λ(1 - e^{-μt})/μ` of the immigrants present at time `t`. -/
def mmImmRate (lam mu t : ℝ) : ℝ≥0 := Real.toNNReal (lam * (1 - exp (-(mu * t))) / mu)

theorem mmImmRate_coe (lam mu t : ℝ) (hl : 0 ≤ lam) (hm : 0 < mu) (ht : 0 ≤ t) :
    (mmImmRate lam mu t : ℝ) = lam * (1 - exp (-(mu * t))) / mu := by
  unfold mmImmRate
  rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg hl (by
    linarith [exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hm.le ht))])) hm.le)]

theorem poissonMeasure_zero_eq_dirac : Po((0 : ℝ≥0)) = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro k
  rw [poissonMeasure_singleton]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [(dirac_eq_zero_iff_notMem (measurableSet_singleton k)).2 (by simp; omega)]
    simp [zero_pow hk.ne']

theorem mmImmigrantsAux_law (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (E L : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hL : ∀ i, Measurable (L i))
    (hElaw : ∀ i, HasLaw (E i) (expMeasure lam) P) (hLlaw : ∀ i, HasLaw (L i) (expMeasure mu) P)
    (hEind : iIndepFun E P) (hLind : iIndepFun L P)
    (hEL : IndepFun (fun ω k => E k ω) (fun ω k => L k ω) P)
    (t : ℝ) (ht : 0 < t) :
    HasLaw (mmImmigrantsAux E L t) Po(mmImmRate lam mu t) P := by
  have hAm := mmImmigrantsAux_measurable E L hE hL t
  refine ⟨hAm.aemeasurable, ?_⟩
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.map_apply hAm (measurableSet_singleton m)]
  have hN : Measurable (fun ω => sourcePoissonCount (fun k => E k ω) t) :=
    (measurable_sourcePoissonCount t).comp (Measurable.of_eval hE)
  have hU : mmImmigrantsAux E L t ⁻¹' {m} = ⋃ n, ({ω | sourcePoissonCount (fun k => E k ω) t = n} ∩
      {ω | mmImmigrantsAux E L t ω = m}) := by
    ext ω; simp
  rw [hU, measure_iUnion]
  · refine (tsum_congr fun n =>
      mmImmigrants_joint P lam mu hl hm E L hE hL hElaw hLlaw hEind hLind hEL t ht n m).trans ?_
    have hPn : ∀ n, P {ω | sourcePoissonCount (fun k => E k ω) t = n} =
        ENNReal.ofReal (exp (-(lam * t)) * (lam * t) ^ n / n.factorial) := by
      intro n
      rw [← sourcePoisson_count_atom_probability P E hE lam hl hElaw hEind t ht.le n,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hsum := thin_hasSum (lam * t) (mmThinProb mu t) m
    have hterm : ∀ n, P {ω | sourcePoissonCount (fun k => E k ω) t = n} *
        Bin(n, mmThinProb mu t) {m} = ENNReal.ofReal
          ((exp (-(lam * t)) * (lam * t) ^ n / n.factorial) *
            ((n.choose m) * (mmThinProb mu t : ℝ) ^ m * (1 - mmThinProb mu t) ^ (n - m))) := by
      intro n
      rw [hPn, binomial_singleton,
        ENNReal.ofReal_mul (p := exp (-(lam * t)) * (lam * t) ^ n / n.factorial) (by positivity)]
    rw [tsum_congr hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) binomial_nonneg)
      hsum.summable, hsum.tsum_eq,
      poissonMeasure_singleton, mmImmRate_coe lam mu t hl.le hm ht.le, mmThinProb_val mu t hm ht]
    congr 1
    have : lam * t * ((1 - exp (-(mu * t))) / (mu * t)) = lam * (1 - exp (-(mu * t))) / mu := by
      field_simp
    rw [this]
  · intro i j hij
    exact Set.disjoint_left.2 fun ω h1 h2 => hij (h1.1.symm.trans h2.1)
  · exact fun n => (hN (measurableSet_singleton n)).inter (hAm (measurableSet_singleton m))

/-- The immigrants still present at time `t ≥ 0` form a Poisson variable of
parameter `λ(1 - e^{-μt})/μ`. -/
theorem mmImmigrants_law (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (E L : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hL : ∀ i, Measurable (L i))
    (hElaw : ∀ i, HasLaw (E i) (expMeasure lam) P) (hLlaw : ∀ i, HasLaw (L i) (expMeasure mu) P)
    (hEind : iIndepFun E P) (hLind : iIndepFun L P)
    (hEL : IndepFun (fun ω k => E k ω) (fun ω k => L k ω) P)
    (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (mmImmigrants E L t) Po(mmImmRate lam mu t) P ∧
      mmImmigrants E L t =ᵐ[P] mmImmigrantsAux E L t := by
  have hae : mmImmigrants E L t =ᵐ[P] mmImmigrantsAux E L t := by
    filter_upwards [sourcePoisson_clock_good_ae P E lam hl hElaw hEind] with ω hω
    exact mmImmigrants_eq_aux E L t ht ω hω.1 hω.2
  refine ⟨?_, hae⟩
  rcases ht.lt_or_eq with ht' | rfl
  · exact (mmImmigrantsAux_law P lam mu hl hm E L hE hL hElaw hLlaw hEind hLind hEL t ht').congr hae
  · have h0 : mmImmigrants E L 0 =ᵐ[P] fun _ => 0 := by
      filter_upwards [sourcePoisson_wait_positive_ae P E lam hl hElaw] with ω hω
      unfold mmImmigrants
      have : {j : ℕ | immigrationArrival E j ω ≤ 0 ∧ 0 < immigrationArrival E j ω + L j ω} = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h
        have : 0 < immigrationArrival E j ω :=
          Finset.sum_pos (fun i _ => hω i) (Finset.nonempty_range_add_one)
        linarith
      rw [this, Set.ncard_empty]
    have hr : mmImmRate lam mu 0 = 0 := by simp [mmImmRate]
    rw [hr, poissonMeasure_zero_eq_dirac]
    refine HasLaw.congr ⟨aemeasurable_const, ?_⟩ h0
    simp

end Joint

theorem conv_singleton_nat (μ ν : Measure ℕ) [SFinite ν] (m : ℕ) :
    (μ ∗ ν) {m} = ∑ x ∈ Finset.range (m + 1), μ {x} * ν {m - x} := by
  rw [← lintegral_indicator_one (measurableSet_singleton m),
    Measure.lintegral_conv (measurable_of_countable _), lintegral_countable']
  have hin : ∀ x : ℕ, ∫⁻ y, ({m} : Set ℕ).indicator 1 (x + y) ∂ν =
      if x ≤ m then ν {m - x} else 0 := by
    intro x
    have : (fun y => ({m} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (x + y)) =
        ({y | x + y = m} : Set ℕ).indicator 1 := by
      funext y; by_cases h : x + y = m <;> simp [Set.indicator, h]
    rw [this, lintegral_indicator_one (Set.to_countable _).measurableSet]
    split_ifs with hx
    · congr 1; ext y; simp; omega
    · have : {y | x + y = m} = (∅ : Set ℕ) := by ext y; simp; omega
      rw [this, measure_empty]
  simp_rw [hin]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [ite_eq_left_iff.2 (fun h => absurd (by simp at hx; omega) h), mul_comm]
  · intro x hx
    rw [ite_eq_right_iff.2 (fun h => absurd h (by simp at hx; omega)), zero_mul]

/-- The Poisson weights `e^{-r} r^n / n!`. -/
def poiW (r : ℝ) (n : ℕ) : ℝ := exp (-r) * r ^ n / n.factorial

theorem poiW_succ (r : ℝ) (n : ℕ) : poiW r (n + 1) = poiW r n * r / (n + 1) := by
  unfold poiW; rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- `Poi(λ/μ)` is invariant for `Q`: `∑_n π(n) Q(n,m) = 0` for every `m`. -/
theorem poisson_invariant_generator (lam mu : ℝ) (hm : 0 < mu) (m : ℕ) :
    HasSum (fun n : ℕ => poiW (lam / mu) n * immigrationDeathGenerator lam mu n m) 0 := by
  have hup := hasSum_ite_eq (m + 1) (poiW (lam / mu) (m + 1) * ((m + 1 : ℕ) * mu))
  have hdi := hasSum_ite_eq m (poiW (lam / mu) m * (-(lam + m * mu)))
  cases m with
  | zero =>
    have h := hup.add hdi
    convert h using 1
    · funext n
      unfold immigrationDeathGenerator bdGen
      split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring)
    · have hm' := hm.ne'; rw [poiW_succ]; push_cast; field_simp; ring
  | succ k =>
    have hdn := hasSum_ite_eq k (poiW (lam / mu) k * lam)
    have h := (hup.add hdi).add hdn
    convert h using 1
    · funext n
      unfold immigrationDeathGenerator bdGen
      split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring)
    · have hm' := hm.ne'; rw [poiW_succ, poiW_succ]; push_cast; field_simp; ring


/-! ### Survival probability and the limit of the transition law -/

/-- `e^{-μt}` as an element of `[0,1]` (clamped; equal to `e^{-μt}` when `μt ≥ 0`). -/
def mmSurvProb (mu t : ℝ) : I :=
  ⟨min 1 (exp (-(mu * t))), le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩

theorem mmSurvProb_val (mu t : ℝ) (h : 0 ≤ mu * t) : (mmSurvProb mu t : ℝ) = exp (-(mu * t)) := by
  simp [mmSurvProb, exp_le_one_iff.2 (neg_nonpos.2 h)]

theorem binomial_conv_poisson_singleton (n : ℕ) (p : I) (r : ℝ≥0) (m : ℕ) :
    (Bin(n, p) ∗ Po(r)) {m} = ENNReal.ofReal (∑ x ∈ Finset.range (m + 1),
      ((n.choose x) * (p : ℝ) ^ x * (1 - p) ^ (n - x)) * poiW r (m - x)) := by
  rw [conv_singleton_nat, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    mul_nonneg binomial_nonneg (by unfold poiW; positivity))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [binomial_singleton, poissonMeasure_singleton, ENNReal.ofReal_mul binomial_nonneg]
  rfl

/-- Line 2176: `Bin(n, e^{-μt}) * Poi(λ(1-e^{-μt})/μ) → Poi(λ/μ)` as `t → ∞`
(pointwise convergence of the probability weights on `ℕ`). -/
theorem binomial_conv_poisson_tendsto (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (n m : ℕ) :
    Tendsto (fun t => (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) {m}) atTop
      (𝓝 (Po(Real.toNNReal (lam / mu)) {m})) := by
  simp_rw [binomial_conv_poisson_singleton]
  rw [poissonMeasure_singleton]
  apply ENNReal.tendsto_ofReal
  have he : Tendsto (fun t => exp (-(mu * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)
  have hp : Tendsto (fun t => (mmSurvProb mu t : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun t => min 1 (exp (-(mu * t)))) atTop (𝓝 (min 1 0)) :=
      tendsto_const_nhds.min he
    simpa [mmSurvProb] using this
  have hr : Tendsto (fun t => (mmImmRate lam mu t : ℝ)) atTop (𝓝 (lam / mu)) := by
    have h1 : Tendsto (fun t => lam * (1 - exp (-(mu * t))) / mu) atTop (𝓝 (lam * (1 - 0) / mu)) :=
      ((tendsto_const_nhds.sub he).const_mul lam).div_const mu
    have h2 := h1.max (tendsto_const_nhds (x := (0 : ℝ)))
    simp only [sub_zero, mul_one] at h2
    rw [max_eq_left (div_nonneg hl.le hm.le)] at h2
    simpa [mmImmRate, Real.coe_toNNReal'] using h2
  have hpoi : ∀ y : ℕ, Continuous (fun r : ℝ => poiW r y) := fun y => by
    unfold poiW; fun_prop
  have hlim : Tendsto (fun t => ∑ x ∈ Finset.range (m + 1),
      ((n.choose x) * (mmSurvProb mu t : ℝ) ^ x * (1 - mmSurvProb mu t) ^ (n - x)) *
        poiW (mmImmRate lam mu t) (m - x)) atTop
      (𝓝 (∑ x ∈ Finset.range (m + 1),
        ((n.choose x) * (0 : ℝ) ^ x * (1 - 0) ^ (n - x)) * poiW (lam / mu) (m - x))) := by
    refine tendsto_finsetSum _ fun x _ => ?_
    exact (((tendsto_const_nhds.mul (hp.pow x)).mul
      ((tendsto_const_nhds.sub hp).pow (n - x)))).mul (((hpoi (m - x)).tendsto _).comp hr)
  convert hlim using 2
  rw [Finset.sum_eq_single 0]
  · simp [Real.coe_toNNReal _ (div_nonneg hl.le hm.le), poiW]
  · intro x _ hx; simp [zero_pow hx]
  · intro h; simp at h

/-! ### Generic transfers -/

/-- Conditioning on `{N = n}` does not change the law of a variable independent of `N`. -/
theorem cond_preimage_of_indep {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℕ} {G : Ω → β}
    (hN : Measurable N) (_hG : Measurable G) (h : IndepFun N G P) (n : ℕ)
    (hn : P {ω | N ω = n} ≠ 0) {B : Set β} (hB : MeasurableSet B) :
    P[G ⁻¹' B | {ω | N ω = n}] = P (G ⁻¹' B) := by
  change P[G ⁻¹' B | N ⁻¹' {n}] = _
  rw [cond_apply (hN (measurableSet_singleton n))]
  have := h.measure_inter_preimage_eq_mul {n} B (measurableSet_singleton n) hB
  rw [this, ← mul_assoc,
    ENNReal.inv_mul_cancel (a := P (N ⁻¹' {n})) hn (measure_ne_top _ _), one_mul]

theorem hasLaw_cond_of_indep {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℕ} {G : Ω → β} {ν : Measure β}
    (hN : Measurable N) (hG : Measurable G) (h : IndepFun N G P) (n : ℕ)
    (hn : P {ω | N ω = n} ≠ 0) (hlaw : HasLaw G ν P) :
    HasLaw G ν (P[|{ω | N ω = n}]) := by
  refine ⟨hG.aemeasurable, ?_⟩
  ext B hB
  rw [Measure.map_apply hG hB, cond_preimage_of_indep P hN hG h n hn hB, ← Measure.map_apply hG hB,
    hlaw.map_eq]

/-- Survivors among `n` initial atoms with iid `Exp(μ)` survival times: `Bin(n, e^{-μt})`. -/
theorem survivors_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (mu : ℝ) (hm : 0 < mu) (V : ℕ → Ω → ℝ) (hV : ∀ k, Measurable (V k))
    (hlaw : ∀ k, HasLaw (V k) (expMeasure mu) P) (hind : iIndepFun V P) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) :
    HasLaw (fun ω => ((Finset.range n).filter (fun k => t < V k ω)).card)
      Bin(n, mmSurvProb mu t) P := by
  classical
  have := isProbabilityMeasure_expMeasure hm
  have hc : (fun ω => ((Finset.range n).filter (fun k => t < V k ω)).card) =
      fun ω => ∑ i : Fin n, (Ioi t).indicator (fun _ => (1 : ℕ)) (V i ω) := by
    funext ω
    rw [card_filter_range_eq_fin, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t < V i ω <;> simp [Set.indicator, h]
  rw [hc]
  have hind' := (hind.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective).comp
    (fun _ => (Ioi t).indicator (fun _ => (1 : ℕ)))
    (fun _ => measurable_const.indicator measurableSet_Ioi)
  have := sourceIidBernoulli_sum_hasLaw P (fun (i : Fin n) ω => (Ioi t).indicator (fun _ => (1 : ℕ)) (V i ω))
    (fun i => (measurable_const.indicator measurableSet_Ioi).comp (hV i)) (mmSurvProb mu t)
    (fun i => ⟨((measurable_const.indicator measurableSet_Ioi).comp (hV i)).aemeasurable, by
      have hcm := Measure.map_map (μ := P) (measurable_const.indicator measurableSet_Ioi :
        Measurable ((Ioi t).indicator fun _ => (1 : ℕ))) (hV i)
      rw [Function.comp_def] at hcm
      rw [← hcm, (hlaw i).map_eq]
      exact map_indicator_bernoulli _ measurableSet_Ioi _
        (by rw [ExponentialMeasureMemoryless.expMeasure_tail_formula mu hm t ht,
          mmSurvProb_val mu t (mul_nonneg hm.le ht), neg_mul])⟩) hind'
  simpa using this

/-! ### The M/M/∞ model of lines 2123–2127 with a random initial number of atoms -/

/-- The atom model of ch-poisson.tex 2123–2127, with a random initial number
`N0` of atoms: initial atoms with survival times `V_k ~ Exp(μ)`, arrival waits
`E_j ~ Exp(λ)` (arrival times `S_j = E_0 + ⋯ + E_j`), lifetimes
`L_j ~ Exp(μ)` of the arrived atoms; all independent (`N0`, `(V_k)`,
`(E_j)`, `(L_j)` are independent families of independent variables). The
law of `N0` is arbitrary. -/
structure SourceMMInfModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam mu : ℝ) where
  N0 : Ω → ℕ
  V : ℕ → Ω → ℝ
  E : ℕ → Ω → ℝ
  L : ℕ → Ω → ℝ
  measurable_N0 : Measurable N0
  measurable_V : ∀ k, Measurable (V k)
  measurable_E : ∀ j, Measurable (E j)
  measurable_L : ∀ j, Measurable (L j)
  law_V : ∀ k, HasLaw (V k) (expMeasure mu) P
  law_E : ∀ j, HasLaw (E j) (expMeasure lam) P
  law_L : ∀ j, HasLaw (L j) (expMeasure mu) P
  iIndep_V : iIndepFun V P
  iIndep_E : iIndepFun E P
  iIndep_L : iIndepFun L P
  indep_N0_V : IndepFun N0 (fun ω k => V k ω) P
  indep_initial_new : IndepFun (fun ω => (N0 ω, fun k => V k ω))
    (fun ω => ((fun k => E k ω), (fun k => L k ω))) P
  indep_E_L : IndepFun (fun ω k => E k ω) (fun ω k => L k ω) P

namespace SourceMMInfModel
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {lam mu : ℝ}

/-- Line 2127: `X_t` = number of atoms present at time `t`. -/
def X (M : SourceMMInfModel P lam mu) (t : ℝ) (ω : Ω) : ℕ :=
  ((Finset.range (M.N0 ω)).filter (fun k => t < M.V k ω)).card + mmImmigrants M.E M.L t ω

omit [IsProbabilityMeasure P] in
/-- On `{N0 = n}` this is exactly the accepted `immigrationCount` with the `n`
initial atoms. -/
theorem X_eq_immigrationCount (M : SourceMMInfModel P lam mu) (t : ℝ) (ω : Ω) (n : ℕ)
    (h : M.N0 ω = n) :
    M.X t ω = immigrationCount (fun k : Fin n => M.V k) M.E M.L t ω := by
  classical
  unfold X immigrationCount mmImmigrants
  rw [h, card_filter_range_eq_fin]

/-- survivors as a function of `(N0, (V_k))`. -/
def survF (t : ℝ) (q : ℕ × (ℕ → ℝ)) : ℕ := ((Finset.range q.1).filter (fun k => t < q.2 k)).card

theorem survF_measurable (t : ℝ) : Measurable (survF t) := by
  classical
  apply measurable_from_prod_countable_right
  intro n
  simp only [survF, Finset.card_filter]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply k)) measurable_const measurable_const

/-- immigrants as a function of `((E_j), (L_j))`. -/
def immF (t : ℝ) (q : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ :=
  mmImmigrantsAux (fun k (q : (ℕ → ℝ) × (ℕ → ℝ)) => q.1 k) (fun k q => q.2 k) t q

theorem immF_measurable (t : ℝ) : Measurable (immF t) :=
  mmImmigrantsAux_measurable _ _ (fun k => (measurable_pi_apply k).comp measurable_fst)
    (fun k => (measurable_pi_apply k).comp measurable_snd) t

omit [IsProbabilityMeasure P] in
theorem W_measurable (M : SourceMMInfModel P lam mu) :
    Measurable (fun ω => (M.N0 ω, fun k => M.V k ω)) :=
  M.measurable_N0.prodMk (Measurable.of_eval M.measurable_V)

omit [IsProbabilityMeasure P] in
theorem H_measurable (M : SourceMMInfModel P lam mu) :
    Measurable (fun ω => ((fun k => M.E k ω), (fun k => M.L k ω))) :=
  (Measurable.of_eval M.measurable_E).prodMk (Measurable.of_eval M.measurable_L)

theorem X_ae_eq (M : SourceMMInfModel P lam mu) (hl : 0 < lam) (hm : 0 < mu) (t : ℝ)
    (ht : 0 ≤ t) :
    M.X t =ᵐ[P] fun ω => survF t (M.N0 ω, fun k => M.V k ω) +
      immF t ((fun k => M.E k ω), (fun k => M.L k ω)) := by
  have h := (mmImmigrants_law P lam mu hl hm M.E M.L M.measurable_E M.measurable_L M.law_E M.law_L
    M.iIndep_E M.iIndep_L M.indep_E_L t ht).2
  filter_upwards [h] with ω hω
  unfold X
  rw [hω]
  rfl

/-- `X_0 = N0` almost surely (initial atoms are alive at time `0`, no
immigrant has arrived yet). -/
theorem X_zero_ae (M : SourceMMInfModel P lam mu) (hl : 0 < lam) (hm : 0 < mu) :
    M.X 0 =ᵐ[P] M.N0 := by
  have hV : ∀ᵐ ω ∂P, ∀ k, 0 < M.V k ω := sourcePoisson_wait_positive_ae P M.V mu hm M.law_V
  have hE := sourcePoisson_wait_positive_ae P M.E lam hl M.law_E
  filter_upwards [hV, hE] with ω hv he
  unfold X mmImmigrants
  have h1 : (Finset.range (M.N0 ω)).filter (fun k => (0 : ℝ) < M.V k ω) = Finset.range (M.N0 ω) :=
    Finset.filter_true_of_mem fun k _ => hv k
  have h2 : {j : ℕ | immigrationArrival M.E j ω ≤ 0 ∧ 0 < immigrationArrival M.E j ω + M.L j ω} =
      ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h
    have : 0 < immigrationArrival M.E j ω :=
      Finset.sum_pos (fun i _ => he i) Finset.nonempty_range_add_one
    linarith
  rw [h1, h2, Finset.card_range, Set.ncard_empty, add_zero]

/-- The event `{X_0 = n}` agrees almost surely with `{N0 = n}`. -/
theorem X_zero_event_ae (M : SourceMMInfModel P lam mu) (hl : 0 < lam) (hm : 0 < mu) (n : ℕ) :
    {ω | M.X 0 ω = n} =ᵐ[P] {ω | M.N0 ω = n} := by
  filter_upwards [M.X_zero_ae hl hm] with ω hω
  change M.X 0 ω = n ↔ M.N0 ω = n
  rw [hω]

/-- Lines 2171–2175: for every `t ≥ 0` and every state `n` charged by the law of
`X_0`, `Loi(X_t | X_0 = n) = Bin(n, e^{-μt}) * Poi(λ(1-e^{-μt})/μ)`. -/
theorem transition_law (M : SourceMMInfModel P lam mu) (hl : 0 < lam) (hm : 0 < mu)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : P {ω | M.X 0 ω = n} ≠ 0) :
    (P[|{ω | M.X 0 ω = n}]).map (M.X t) = Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t) := by
  set s := {ω | M.N0 ω = n}
  have hse := M.X_zero_event_ae hl hm n
  have hcond : P[|{ω | M.X 0 ω = n}] = P[|s] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hse,
      Measure.restrict_congr_set hse]
  have hsn : P s ≠ 0 := by rwa [← measure_congr hse]
  have hs : MeasurableSet s := M.measurable_N0 (measurableSet_singleton n)
  rw [hcond]
  have : IsProbabilityMeasure (P[|s]) := cond_isProbabilityMeasure hsn
  set Sn : Ω → ℕ := fun ω => survF t (n, fun k => M.V k ω)
  set A : Ω → ℕ := fun ω => immF t ((fun k => M.E k ω), (fun k => M.L k ω))
  have hVv : Measurable (fun ω k => M.V k ω) := Measurable.of_eval M.measurable_V
  have hSnm : Measurable Sn :=
    (survF_measurable t).comp (measurable_const.prodMk hVv)
  have hAm : Measurable A := (immF_measurable t).comp M.H_measurable
  -- independence of `N0` from `Sn` and from `A`
  have hNS : IndepFun M.N0 Sn P :=
    M.indep_N0_V.comp measurable_id ((survF_measurable t).comp (measurable_const.prodMk measurable_id))
  have hNA : IndepFun M.N0 A P :=
    M.indep_initial_new.comp measurable_fst (immF_measurable t)
  -- laws under `P`
  have hSlaw : HasLaw Sn Bin(n, mmSurvProb mu t) P := by
    have := survivors_law P mu hm M.V M.measurable_V M.law_V M.iIndep_V t ht n
    exact this
  have hAlaw : HasLaw A Po(mmImmRate lam mu t) P := by
    have h := mmImmigrants_law P lam mu hl hm M.E M.L M.measurable_E M.measurable_L M.law_E M.law_L
      M.iIndep_E M.iIndep_L M.indep_E_L t ht
    exact h.1.congr h.2.symm
  -- laws under the conditional probability
  have hSc := hasLaw_cond_of_indep P M.measurable_N0 hSnm hNS n hsn hSlaw
  have hAc := hasLaw_cond_of_indep P M.measurable_N0 hAm hNA n hsn hAlaw
  -- independence under the conditional probability
  have hSA : IndepFun Sn A (P[|s]) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro B1 B2 hB1 hB2
    rw [cond_preimage_of_indep P M.measurable_N0 hSnm hNS n hsn hB1,
      cond_preimage_of_indep P M.measurable_N0 hAm hNA n hsn hB2, cond_apply hs]
    have hC : MeasurableSet {q : ℕ × (ℕ → ℝ) | q.1 = n ∧ survF t (n, q.2) ∈ B1} :=
      (measurable_fst (measurableSet_singleton n)).inter
        (hB1.preimage ((survF_measurable t).comp (measurable_const.prodMk measurable_snd)))
    have hD : MeasurableSet (immF t ⁻¹' B2) := (immF_measurable t) hB2
    have h1 := M.indep_initial_new.measure_inter_preimage_eq_mul _ _ hC hD
    have he1 : s ∩ (Sn ⁻¹' B1 ∩ A ⁻¹' B2) =
        (fun ω => (M.N0 ω, fun k => M.V k ω)) ⁻¹' {q | q.1 = n ∧ survF t (n, q.2) ∈ B1} ∩
          (fun ω => ((fun k => M.E k ω), (fun k => M.L k ω))) ⁻¹' (immF t ⁻¹' B2) := by
      ext ω; simp [s, Sn, A, and_assoc]
    have he2 : (fun ω => (M.N0 ω, fun k => M.V k ω)) ⁻¹' {q | q.1 = n ∧ survF t (n, q.2) ∈ B1} =
        M.N0 ⁻¹' {n} ∩ Sn ⁻¹' B1 := by
      ext ω; simp [Sn]
    rw [he1, h1, he2, hNS.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n) hB1]
    change (P s)⁻¹ * (P s * P (Sn ⁻¹' B1) * P (A ⁻¹' B2)) = _
    rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hsn (measure_ne_top _ _), one_mul]
  have hsum : HasLaw (Sn + A) (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) (P[|s]) :=
    IndepFun.hasLaw_add hSc hAc hSA
  -- `X_t = Sn + A` almost surely under the conditional probability
  have hae : M.X t =ᵐ[P[|s]] Sn + A := by
    have h1 := (cond_absolutelyContinuous (μ := P) (s := s)).ae_le (M.X_ae_eq hl hm t ht)
    filter_upwards [h1, ae_cond_mem hs] with ω hω hωs
    rw [hω]
    simp only [Pi.add_apply, Sn, A]
    rw [show M.N0 ω = n from hωs]
  exact (hsum.congr hae).map_eq

/-- Line 2176: `Loi(X_t | X_0 = n) → Poi(λ/μ)` as `t → ∞` (convergence of the
probability weights at every `m ∈ ℕ`). -/
theorem transition_law_tendsto (M : SourceMMInfModel P lam mu) (hl : 0 < lam) (hm : 0 < mu)
    (n : ℕ) (hn : P {ω | M.X 0 ω = n} ≠ 0) (m : ℕ) :
    Tendsto (fun t => (P[|{ω | M.X 0 ω = n}]).map (M.X t) {m}) atTop
      (𝓝 (Po(Real.toNNReal (lam / mu)) {m})) := by
  refine (binomial_conv_poisson_tendsto lam mu hl hm n m).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [M.transition_law hl hm t ht n hn]

/-- Lines 2183–2186: if `X_0 ~ Poi(λ/μ)` then `X_t ~ Poi(λ/μ)` for every `t ≥ 0`. -/
theorem poisson_stationary (M : SourceMMInfModel P lam mu) (hl : 0 < lam) (hm : 0 < mu)
    (h0 : HasLaw (M.X 0) Po(Real.toNNReal (lam / mu)) P) (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (M.X t) Po(Real.toNNReal (lam / mu)) P := by
  classical
  set ρ := lam / mu with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hl.le hm.le
  have hN0 : HasLaw M.N0 Po(Real.toNNReal ρ) P := h0.congr (M.X_zero_ae hl hm).symm
  set Sv : Ω → ℕ := fun ω => survF t (M.N0 ω, fun k => M.V k ω)
  set A : Ω → ℕ := fun ω => immF t ((fun k => M.E k ω), (fun k => M.L k ω))
  have hVv : Measurable (fun ω k => M.V k ω) := Measurable.of_eval M.measurable_V
  have hSvm : Measurable Sv := (survF_measurable t).comp M.W_measurable
  have hAm : Measurable A := (immF_measurable t).comp M.H_measurable
  set p := mmSurvProb mu t
  have hpv : (p : ℝ) = exp (-(mu * t)) := mmSurvProb_val mu t (mul_nonneg hm.le ht)
  -- law of the survivors: Poisson thinning of `N0`
  have hSlaw : HasLaw Sv Po(Real.toNNReal (ρ * p)) P := by
    refine ⟨hSvm.aemeasurable, ?_⟩
    apply Measure.ext_of_singleton
    intro m
    rw [Measure.map_apply hSvm (measurableSet_singleton m)]
    have hU : Sv ⁻¹' {m} = ⋃ n, (M.N0 ⁻¹' {n} ∩
        (fun ω => survF t (n, fun k => M.V k ω)) ⁻¹' {m}) := by
      ext ω; simp [Sv]
    have hSn : ∀ n, Measurable (fun ω => survF t (n, fun k => M.V k ω)) := fun n =>
      (survF_measurable t).comp (measurable_const.prodMk hVv)
    rw [hU, measure_iUnion (f := fun n => M.N0 ⁻¹' {n} ∩
        (fun ω => survF t (n, fun k => M.V k ω)) ⁻¹' {m}) (fun i j hij => Set.disjoint_left.2 fun ω h1 h2 =>
      hij (h1.1.symm.trans h2.1)) (fun n => (M.measurable_N0 (measurableSet_singleton n)).inter
        (hSn n (measurableSet_singleton m)))]
    have hterm : ∀ n, P (M.N0 ⁻¹' {n} ∩ (fun ω => survF t (n, fun k => M.V k ω)) ⁻¹' {m}) =
        ENNReal.ofReal ((exp (-ρ) * ρ ^ n / n.factorial) *
          ((n.choose m) * (p : ℝ) ^ m * (1 - p) ^ (n - m))) := by
      intro n
      have hind : IndepFun M.N0 (fun ω => survF t (n, fun k => M.V k ω)) P :=
        M.indep_N0_V.comp measurable_id
          ((survF_measurable t).comp (measurable_const.prodMk measurable_id))
      rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n)
        (measurableSet_singleton m)]
      have h1 : P (M.N0 ⁻¹' {n}) = ENNReal.ofReal (exp (-ρ) * ρ ^ n / n.factorial) := by
        rw [← Measure.map_apply M.measurable_N0 (measurableSet_singleton n), hN0.map_eq,
          poissonMeasure_singleton, Real.coe_toNNReal _ hρ0]
      have h2 : P ((fun ω => survF t (n, fun k => M.V k ω)) ⁻¹' {m}) = Bin(n, p) {m} := by
        rw [← Measure.map_apply (hSn n) (measurableSet_singleton m)]
        show (P.map (fun ω => ((Finset.range n).filter fun k => t < M.V k ω).card)) {m} = _
        rw [(survivors_law P mu hm M.V M.measurable_V M.law_V M.iIndep_V t ht n).map_eq]
      rw [h1, h2, binomial_singleton, ENNReal.ofReal_mul (p := exp (-ρ) * ρ ^ n / n.factorial)
        (div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hρ0 n)) (Nat.cast_nonneg _))]
    rw [tsum_congr hterm]
    have hsum := thin_hasSum ρ p m
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
      (div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hρ0 n)) (Nat.cast_nonneg _)) binomial_nonneg)
      hsum.summable, hsum.tsum_eq, poissonMeasure_singleton,
      Real.coe_toNNReal _ (mul_nonneg hρ0 p.2.1)]
  have hAlaw : HasLaw A Po(mmImmRate lam mu t) P := by
    have h := mmImmigrants_law P lam mu hl hm M.E M.L M.measurable_E M.measurable_L M.law_E M.law_L
      M.iIndep_E M.iIndep_L M.indep_E_L t ht
    exact h.1.congr h.2.symm
  have hind : IndepFun Sv A P :=
    M.indep_initial_new.comp (survF_measurable t) (immF_measurable t)
  have hsum := IndepFun.hasLaw_add_poissonMeasure hind hSlaw hAlaw
  have hr : Real.toNNReal (ρ * p) + mmImmRate lam mu t = Real.toNNReal ρ := by
    apply NNReal.eq
    rw [NNReal.coe_add, mmImmRate_coe lam mu t hl.le hm ht, Real.coe_toNNReal _ hρ0,
      Real.coe_toNNReal _ (mul_nonneg hρ0 p.2.1), hpv, hρ]
    field_simp
    ring
  rw [hr] at hsum
  exact hsum.congr (M.X_ae_eq hl hm t ht)

end SourceMMInfModel

/-- Deterministic initial number `n` (the event `{X_0 = n}` of lines 2128ff):
with the accepted atom count `immigrationCount`, for every `t ≥ 0`,
`X_t ~ Bin(n, e^{-μt}) * Poi(λ(1-e^{-μt})/μ)`. -/
theorem immigrationCount_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (n : ℕ)
    (V E L : ℕ → Ω → ℝ) (hV : ∀ k, Measurable (V k)) (hE : ∀ j, Measurable (E j))
    (hL : ∀ j, Measurable (L j))
    (hVlaw : ∀ k, HasLaw (V k) (expMeasure mu) P) (hElaw : ∀ j, HasLaw (E j) (expMeasure lam) P)
    (hLlaw : ∀ j, HasLaw (L j) (expMeasure mu) P)
    (hVind : iIndepFun V P) (hEind : iIndepFun E P) (hLind : iIndepFun L P)
    (hVEL : IndepFun (fun ω k => V k ω) (fun ω => ((fun k => E k ω), (fun k => L k ω))) P)
    (hEL : IndepFun (fun ω k => E k ω) (fun ω k => L k ω) P) (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (immigrationCount (fun k : Fin n => V k) E L t)
      (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) P := by
  let M : SourceMMInfModel P lam mu :=
    { N0 := fun _ => n, V := V, E := E, L := L
      measurable_N0 := measurable_const, measurable_V := hV, measurable_E := hE,
      measurable_L := hL, law_V := hVlaw, law_E := hElaw, law_L := hLlaw,
      iIndep_V := hVind, iIndep_E := hEind, iIndep_L := hLind,
      indep_N0_V := indepFun_const_left n _
      indep_initial_new := hVEL.comp (measurable_const.prodMk measurable_id) measurable_id
      indep_E_L := hEL }
  have hs : {ω | M.X 0 ω = n} =ᵐ[P] (Set.univ : Set Ω) := by
    filter_upwards [M.X_zero_ae hl hm] with ω hω
    simp only [eq_iff_iff, Set.mem_univ, iff_true]
    exact hω
  have hpos : P {ω | M.X 0 ω = n} ≠ 0 := by rw [measure_congr hs]; simp
  have hlaw := M.transition_law hl hm t ht n hpos
  have hc : P[|{ω | M.X 0 ω = n}] = P := by
    rw [ProbabilityTheory.cond, measure_congr hs, Measure.restrict_congr_set hs]
    simp
  rw [hc] at hlaw
  have hX : M.X t = immigrationCount (fun k : Fin n => V k) E L t :=
    funext fun ω => M.X_eq_immigrationCount t ω n rfl
  refine ⟨?_, by rw [← hX]; exact hlaw⟩
  rw [← hX]
  refine AEMeasurable.congr ?_ (M.X_ae_eq hl hm t ht).symm
  exact (((SourceMMInfModel.survF_measurable t).comp M.W_measurable).add
    ((SourceMMInfModel.immF_measurable t).comp M.H_measurable)).aemeasurable

/-! ### Source endpoints -/

/-- ch-poisson.tex 2169–2175 (`P_t(n,·) = Loi(X_t | X_0 = n) = Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)`)
for the actual atom-count process `X` of lines 2123–2127: for every `t ≥ 0`
and every state `n` charged by `Loi(X_0)`, the conditional law of `X_t`
given `X_0 = n` is the convolution of the binomial law of parameters
`n, e^{-μt}` and the Poisson law of parameter `λ(1-e^{-μt})/μ` (the
parameters are displayed explicitly). -/
theorem source_immigrationDeath_transition_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam mu : ℝ} (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) (t : ℝ) (ht : 0 ≤ t) (n : ℕ)
    (hn : P {ω | M.X 0 ω = n} ≠ 0) :
    (P[|{ω | M.X 0 ω = n}]).map (M.X t) = Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t) ∧
    (mmSurvProb mu t : ℝ) = exp (-(mu * t)) ∧
    (mmImmRate lam mu t : ℝ) = lam * (1 - exp (-(mu * t))) / mu :=
  ⟨M.transition_law hl hm t ht n hn, mmSurvProb_val mu t (mul_nonneg hm.le ht),
    mmImmRate_coe lam mu t hl.le hm ht⟩

/-- Same statement on the event `{X_0 = n}` realized with exactly `n` initial
atoms, for the accepted atom count `immigrationCount` of
`SourceImmigrationDeathClocks`. -/
theorem source_immigrationDeath_transition_law_fixed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (n : ℕ)
    (V E L : ℕ → Ω → ℝ) (hV : ∀ k, Measurable (V k)) (hE : ∀ j, Measurable (E j))
    (hL : ∀ j, Measurable (L j))
    (hVlaw : ∀ k, HasLaw (V k) (expMeasure mu) P) (hElaw : ∀ j, HasLaw (E j) (expMeasure lam) P)
    (hLlaw : ∀ j, HasLaw (L j) (expMeasure mu) P)
    (hVind : iIndepFun V P) (hEind : iIndepFun E P) (hLind : iIndepFun L P)
    (hVEL : IndepFun (fun ω k => V k ω) (fun ω => ((fun k => E k ω), (fun k => L k ω))) P)
    (hEL : IndepFun (fun ω k => E k ω) (fun ω k => L k ω) P) (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (immigrationCount (fun k : Fin n => V k) E L t)
      (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) P :=
  immigrationCount_law P lam mu hl hm n V E L hV hE hL hVlaw hElaw hLlaw hVind hEind hLind hVEL hEL t ht

/-- ch-poisson.tex 2176–2177 (`… → Poi(λ/μ)` as `t → ∞`): the weights of
`Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)`, hence of `Loi(X_t | X_0 = n)`, converge
at every `m ∈ ℕ` to those of `Poi(λ/μ)`. -/
theorem source_immigrationDeath_transition_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam mu : ℝ} (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) (n : ℕ) :
    (∀ m, Tendsto (fun t => (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) {m}) atTop
      (𝓝 (Po(Real.toNNReal (lam / mu)) {m}))) ∧
    (P {ω | M.X 0 ω = n} ≠ 0 → ∀ m, Tendsto (fun t => (P[|{ω | M.X 0 ω = n}]).map (M.X t) {m})
      atTop (𝓝 (Po(Real.toNNReal (lam / mu)) {m}))) :=
  ⟨binomial_conv_poisson_tendsto lam mu hl hm n, fun hn m => M.transition_law_tendsto hl hm n hn m⟩

/-- ch-poisson.tex 2183–2184: `Poi(λ/μ)` is invariant for `Q`, i.e.
`∑_n Poi(λ/μ)({n}) Q(n,m) = 0` for every `m` (with the accepted M/M/∞ generator). -/
theorem source_immigrationDeath_poisson_invariant_generator (lam mu : ℝ) (hl : 0 < lam)
    (hm : 0 < mu) (m : ℕ) :
    HasSum (fun n : ℕ => (Po(Real.toNNReal (lam / mu))).real {n} *
      immigrationDeathGenerator lam mu n m) 0 := by
  have h := poisson_invariant_generator lam mu hm m
  convert h using 2 with n
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (div_nonneg hl.le hm.le)]
  rfl

/-- ch-poisson.tex 2184–2186: if `X_0 ~ Poi(λ/μ)` then `X_t ~ Poi(λ/μ)` for
every `t ≥ 0`, for the actual atom-count process. -/
theorem source_immigrationDeath_poisson_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam mu : ℝ} (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) (h0 : HasLaw (M.X 0) Po(Real.toNNReal (lam / mu)) P)
    (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (M.X t) Po(Real.toNNReal (lam / mu)) P :=
  M.poisson_stationary hl hm h0 t ht

/-- The immigrants still present at time `t ≥ 0` (independent Poisson arrivals
with `Exp(μ)` lifetimes) form a `Poi(λ(1-e^{-μt})/μ)` variable. -/
theorem source_immigrationDeath_immigrants_poisson {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (E L : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hL : ∀ i, Measurable (L i))
    (hElaw : ∀ i, HasLaw (E i) (expMeasure lam) P) (hLlaw : ∀ i, HasLaw (L i) (expMeasure mu) P)
    (hEind : iIndepFun E P) (hLind : iIndepFun L P)
    (hEL : IndepFun (fun ω k => E k ω) (fun ω k => L k ω) P) (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (mmImmigrants E L t) Po(mmImmRate lam mu t) P :=
  (mmImmigrants_law P lam mu hl hm E L hE hL hElaw hLlaw hEind hLind hEL t ht).1

end ProSto.Poisson
