import ProSto.Basics.SlutskyLevyClosure
import ProSto.Basics.SlutskyCharacteristicExpectation
import ProSto.Basics.SourceConvergenceConverses
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.CentralLimitTheorem

/-! ch-rappels.tex lines 575–625: continuous mapping, Slutsky's lemma, its
product/sum/quotient corollaries, the studentized central limit theorem, the
characteristic-function proof, and its extension to independent coordinates.

Convergence in law is Mathlib's `TendstoInDistribution` (weak convergence of
the laws). The limits `X`, `Y` live on an arbitrary probability space
`(Ω', ν)`, not necessarily the space carrying `Xₙ, Yₙ`; "`Y` constante" is
encoded as `Y = c` `ν`-almost surely. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory
noncomputable section
namespace ProSto.Basics

section helpers
variable {ι E Ω' Ω'' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {m'' : MeasurableSpace Ω''} {ν' : Measure Ω''} [IsProbabilityMeasure ν']
  [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]

/-- Convergence in law only depends on the law of the limit. -/
theorem tendstoInDistribution_of_limit_law {X : (i : ι) → Ω i → E} {l : Filter ι}
    {Z : Ω' → E} {Z' : Ω'' → E} (h : TendstoInDistribution X l Z μ ν)
    (hZ' : AEMeasurable Z' ν') (hlaw : ν.map Z = ν'.map Z') :
    TendstoInDistribution X l Z' μ ν' := by
  refine ⟨h.forall_aemeasurable, hZ', ?_⟩
  have he : (⟨ν'.map Z', inferInstance⟩ : ProbabilityMeasure E) = ⟨ν.map Z, inferInstance⟩ :=
    Subtype.ext hlaw.symm
  rw [he]; exact h.tendsto

end helpers

/-- Convergence in law to an almost surely constant limit gives convergence
in probability to that constant (line 601, "Comme `Y` est constante"). -/
theorem source_tendstoInMeasure_of_law_ae_const {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] (Y : ℕ → Ω → ℝ) (Yl : Ω' → ℝ) (c : ℝ)
    (hc : ∀ᵐ ω ∂ν, Yl ω = c) (h : TendstoInDistribution Y atTop Yl (fun _ => P) ν) :
    TendstoInMeasure P Y atTop (fun _ => c) := by
  let Y' := fun n => (h.forall_aemeasurable n).mk (Y n)
  have hm : ∀ n, Measurable (Y' n) := fun n => (h.forall_aemeasurable n).measurable_mk
  have hae : ∀ n, Y n =ᵐ[P] Y' n := fun n => (h.forall_aemeasurable n).ae_eq_mk
  have hlaw : ν.map Yl = P.map (fun _ : Ω => c) := by
    rw [Measure.map_congr hc, Measure.map_const, Measure.map_const]; simp
  have h' : TendstoInDistribution Y' atTop (fun _ : Ω => c) (fun _ => P) P :=
    tendstoInDistribution_of_limit_law (h.congr hae EventuallyEq.rfl) aemeasurable_const hlaw
  have pr := source_weak_to_probability_at_ae_constant (P := P) Y' (fun _ => c) (c := c) hm
    EventuallyEq.rfl h'
  have mid : TendstoInMeasure P Y' atTop (fun _ => c) :=
    tendstoInMeasure_iff_measureReal_dist.mpr pr
  exact mid.congr_left (fun n => (hae n).symm)

/-- Convergence in probability to a constant is preserved by a map continuous
at that constant (no measurability of the map is needed). -/
theorem source_tendstoInMeasure_comp_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Y : ℕ → Ω → ℝ) (c : ℝ) (g : ℝ → ℝ) (hg : ContinuousAt g c)
    (h : TendstoInMeasure P Y atTop (fun _ => c)) :
    TendstoInMeasure P (fun n ω => g (Y n ω)) atTop (fun _ => g c) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := (Metric.continuousAt_iff.mp hg) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h η hη)
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  exact absurd (hmod (lt_of_not_ge hlt)) (not_lt.mpr hω)

/-- Lines 575–578, continuous mapping theorem, proved as in the source:
for every bounded continuous `g`, `g ∘ f` is bounded continuous. -/
theorem source_continuous_mapping {ι E F Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι} (f : E → F) (hf : Continuous f)
    (h : TendstoInDistribution X l Z μ ν) :
    TendstoInDistribution (fun i ω => f (X i ω)) l (fun ω => f (Z ω)) μ ν := by
  have hX : ∀ i, AEMeasurable (fun ω => f (X i ω)) (μ i) :=
    fun i => hf.measurable.comp_aemeasurable (h.forall_aemeasurable i)
  have hZ : AEMeasurable (fun ω => f (Z ω)) ν := hf.measurable.comp_aemeasurable h.aemeasurable_limit
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ]
  intro g
  have hgf := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).mp h (g.compContinuous ⟨f, hf⟩)
  simpa using hgf

/-- Lines 580–583, Slutsky's lemma: `Xₙ → X` and `Yₙ → Y` in law with `Y`
(a.s.) constant imply `(Xₙ,Yₙ) → (X,Y)` in law. -/
theorem source_slutsky {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → ℝ) (Xl Yl : Ω' → ℝ) (c : ℝ) (hc : ∀ᵐ ω ∂ν, Yl ω = c)
    (hX : TendstoInDistribution X atTop Xl (fun _ => P) ν)
    (hY : TendstoInDistribution Y atTop Yl (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop (fun ω => (Xl ω, Yl ω))
      (fun _ => P) ν := by
  have tm := source_tendstoInMeasure_of_law_ae_const Y Yl c hc hY
  have h := hX.prodMk_of_tendstoInMeasure_const X Y Xl tm hY.forall_aemeasurable
  exact h.congr (fun _ => EventuallyEq.rfl) (hc.mono fun ω hω => by simp [hω])

/-- Line 585: `XₙYₙ → XY` in law. -/
theorem source_slutsky_mul {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → ℝ) (Xl Yl : Ω' → ℝ) (c : ℝ) (hc : ∀ᵐ ω ∂ν, Yl ω = c)
    (hX : TendstoInDistribution X atTop Xl (fun _ => P) ν)
    (hY : TendstoInDistribution Y atTop Yl (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => X n ω * Y n ω) atTop (fun ω => Xl ω * Yl ω)
      (fun _ => P) ν :=
  source_continuous_mapping (fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
    (source_slutsky X Y Xl Yl c hc hX hY)

/-- Line 586: `Xₙ + Yₙ → X + Y` in law. -/
theorem source_slutsky_add {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → ℝ) (Xl Yl : Ω' → ℝ) (c : ℝ) (hc : ∀ᵐ ω ∂ν, Yl ω = c)
    (hX : TendstoInDistribution X atTop Xl (fun _ => P) ν)
    (hY : TendstoInDistribution Y atTop Yl (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop (fun ω => Xl ω + Yl ω)
      (fun _ => P) ν :=
  source_continuous_mapping (fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)
    (source_slutsky X Y Xl Yl c hc hX hY)

/-- Line 587: `Xₙ/Yₙ → X/Y` in law when the constant `Y = c` is nonzero.
Sharper than the source: no assumption `Yₙ ≠ 0` is needed (on `{Yₙ = 0}`,
whose probability tends to `0`, Lean's convention `x/0 = 0` is used; under the
source's assumption `Yₙ ≠ 0` this is the ordinary quotient). -/
theorem source_slutsky_div {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → ℝ) (Xl Yl : Ω' → ℝ) (c : ℝ) (hc0 : c ≠ 0) (hc : ∀ᵐ ω ∂ν, Yl ω = c)
    (hX : TendstoInDistribution X atTop Xl (fun _ => P) ν)
    (hY : TendstoInDistribution Y atTop Yl (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => X n ω / Y n ω) atTop (fun ω => Xl ω / Yl ω)
      (fun _ => P) ν := by
  have tm := source_tendstoInMeasure_of_law_ae_const Y Yl c hc hY
  have ti := source_tendstoInMeasure_comp_continuousAt Y c (fun x => x⁻¹)
    (continuousAt_inv₀ hc0) tm
  have h := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) ti
    (fun n => (hY.forall_aemeasurable n).inv)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (hc.mono fun ω hω => ?_)
  · simp [div_eq_mul_inv]
  · simp [hω, div_eq_mul_inv]

/-- Lines 590–596, studentized central limit theorem: for iid square-integrable
copies with `σ² = Var(X) > 0` and any estimator `σ̂ₙ → σ` in law,
`√n/σ̂ₙ ((X₁+⋯+Xₙ)/n − m) → 𝒩(0,1)` in law. -/
theorem source_studentized_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hL2 : MemLp (X 0) 2 P) (hi : iIndepFun X P)
    (heq : ∀ i, IdentDistrib (X i) (X 0) P P) (hv : 0 < Var[X 0; P])
    (σhat : ℕ → Ω → ℝ)
    (hσ : TendstoInDistribution σhat atTop (fun _ : Ω => Real.sqrt (Var[X 0; P])) (fun _ => P) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n:ℝ) / σhat n ω * ((∑ i ∈ Finset.range n, X i ω) / n - ∫ z, X 0 z ∂P))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  set σ := Real.sqrt (Var[X 0; P]) with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hv
  let μg := gaussianReal 0 Var[X 0; P].toNNReal
  have law : HasLaw id μg μg := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub law hL2 hi heq
  have tm := source_tendstoInMeasure_of_law_ae_const σhat (fun _ : Ω => σ) σ
    (ae_of_all _ fun _ => rfl) hσ
  have ti := source_tendstoInMeasure_comp_continuousAt σhat σ (fun x => x⁻¹)
    (continuousAt_inv₀ hσpos.ne') tm
  have h := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) ti
    (fun n => (hσ.forall_aemeasurable n).inv)
  have h2 : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n:ℝ) / σhat n ω *
        ((∑ i ∈ Finset.range n, X i ω) / n - ∫ z, X 0 z ∂P))
      atTop (fun x => x * σ⁻¹) (fun _ => P) μg := by
    refine h.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
    dsimp only
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnr).ne'
    have k2 : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt hnr.le
    by_cases hz : σhat n ω = 0
    · simp [hz]
    field_simp
    simp only [k2]
  refine tendstoInDistribution_of_limit_law h2 measurable_id.aemeasurable ?_
  rw [Measure.map_id, gaussianReal_map_mul_const]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (variance_nonneg _ _),
      NNReal.coe_one, inv_pow, hσdef, Real.sq_sqrt (variance_nonneg _ _)]
    exact inv_mul_cancel₀ hv.ne'

/-- Lines 623–624: the lemma extends to the case where `Xₙ` and `Yₙ` are
independent for each `n`, and `X` and `Y` are independent (no constancy of
`Y` is then needed). -/
theorem source_slutsky_independent {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (X Y : (n : ℕ) → Ω n → ℝ) (Xl Yl : Ω' → ℝ)
    (hind : ∀ n, IndepFun (X n) (Y n) (μ n)) (hindl : IndepFun Xl Yl ν)
    (hX : TendstoInDistribution X atTop Xl μ ν) (hY : TendstoInDistribution Y atTop Yl μ ν) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop (fun ω => (Xl ω, Yl ω)) μ ν := by
  refine ⟨fun n => (hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n),
    hX.aemeasurable_limit.prodMk hY.aemeasurable_limit, ?_⟩
  have hn : ∀ n, (⟨(μ n).map (fun ω => (X n ω, Y n ω)), inferInstance⟩ :
      ProbabilityMeasure (ℝ × ℝ)) =
      ProbabilityMeasure.prod (⟨(μ n).map (X n), inferInstance⟩ : ProbabilityMeasure ℝ)
        ⟨(μ n).map (Y n), inferInstance⟩ := fun n =>
    Subtype.ext ((indepFun_iff_map_prod_eq_prod_map_map (hX.forall_aemeasurable n)
      (hY.forall_aemeasurable n)).mp (hind n))
  have hl : (⟨ν.map (fun ω => (Xl ω, Yl ω)), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) =
      ProbabilityMeasure.prod (⟨ν.map Xl, inferInstance⟩ : ProbabilityMeasure ℝ)
        ⟨ν.map Yl, inferInstance⟩ :=
    Subtype.ext ((indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable_limit
      hY.aemeasurable_limit).mp hindl)
  simp_rw [hn, hl]
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp (hX.tendsto.prodMk_nhds hY.tendsto)

private theorem unit_phase_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z) :
    Integrable (fun ω => Complex.exp ((Z ω : ℝ) * Complex.I)) μ := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
  · exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hZ).mul_const _)).aestronglyMeasurable
  · rw [Complex.norm_exp_ofReal_mul_I]

/-- Lines 599–622, the source's characteristic-function proof of Slutsky, on a
common probability space with the source's bounded-continuous-test definition
of convergence in law: (a) `Yₙ → y` in probability; (b) the first display,
`|E e^{itXₙ+isYₙ} − E e^{itXₙ+isy}| ≤ 2ε+ε` eventually (with `η` from uniform
continuity of `u ↦ e^{iu}` and the threshold from (a)); (c) the second
display, `E e^{itXₙ+isy} → E e^{itX+isy}`; (d) the resulting joint convergence
in law (Lévy's theorem, implicit in the source). -/
theorem source_slutsky_characteristic_proof
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn Y : ℕ → Ω → ℝ) (X : Ω → ℝ) (y : ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hYn : ∀ n, Measurable (Y n)) (hX : Measurable X)
    (hLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Xn n ω) ∂μ) atTop (𝓝 (∫ ω, f (X ω) ∂μ)))
    (hYLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Y n ω) ∂μ) atTop (𝓝 (f y))) :
    (∀ η : ℝ, 0 < η → Tendsto (fun n => μ.real {ω | η ≤ |Y n ω - y|}) atTop (𝓝 0)) ∧
    (∀ t s ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n ≥ N,
      ‖(∫ ω, Complex.exp ((t * Xn n ω + s * Y n ω : ℝ) * Complex.I) ∂μ) -
        ∫ ω, Complex.exp ((t * Xn n ω + s * y : ℝ) * Complex.I) ∂μ‖ ≤ 3 * ε) ∧
    (∀ t s : ℝ, Tendsto
      (fun n => ∫ ω, Complex.exp ((t * Xn n ω + s * y : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 (∫ ω, Complex.exp ((t * X ω + s * y : ℝ) * Complex.I) ∂μ))) ∧
    TendstoInDistribution (fun n ω => (Xn n ω, Y n ω)) atTop (fun ω => (X ω, y))
      (fun _ : ℕ => μ) μ := by
  have hprob := convergenceInLaw_const_implies_tendstoInMeasure μ Y y hYn hYLaw
  refine ⟨hprob, ?_, fun t s => constant_coordinate_characteristic_integral_tendsto μ Xn X
    hXn hX hLaw t s y, slutsky_tendstoInDistribution μ Xn Y X y hXn hYn hX hLaw hYLaw⟩
  intro t s ε hε
  obtain ⟨η, hη, hmod⟩ := characteristic_exponential_uniform_modulus s ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hprob η hη).eventually (ge_mem_nhds hε))
  refine ⟨η, hη, N, fun n hn => ?_⟩
  let phase : ℕ → Ω → ℂ := fun n ω => Complex.exp ((t * Xn n ω : ℝ) * Complex.I)
  have m1 : ∀ n, Measurable (fun ω => t * Xn n ω + s * Y n ω) := fun n =>
    (measurable_const.mul (hXn n)).add (measurable_const.mul (hYn n))
  have m2 : ∀ n, Measurable (fun ω => t * Xn n ω + s * y) := fun n =>
    (measurable_const.mul (hXn n)).add measurable_const
  have hInt : ∀ n, Integrable (fun ω => phase n ω *
      (Complex.exp ((s * Y n ω : ℝ) * Complex.I) - Complex.exp ((s * y : ℝ) * Complex.I))) μ := by
    intro n
    have h1 := unit_phase_integrable μ _ (m1 n)
    have h2 := unit_phase_integrable μ _ (m2 n)
    refine (h1.sub h2).congr (ae_of_all _ fun ω => ?_)
    simp only [phase, mul_sub, ← Complex.exp_add, Complex.ofReal_add, add_mul, Pi.sub_apply]
  have hb := slutsky_characteristic_expectation_perturbation μ Y y s η ε hε hYn phase
    (fun n ω => Complex.norm_exp_ofReal_mul_I _) hmod N hN hInt n hn
  have he : (∫ ω, Complex.exp ((t * Xn n ω + s * Y n ω : ℝ) * Complex.I) ∂μ) -
      ∫ ω, Complex.exp ((t * Xn n ω + s * y : ℝ) * Complex.I) ∂μ =
      ∫ ω, phase n ω * (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
        Complex.exp ((s * y : ℝ) * Complex.I)) ∂μ := by
    rw [← integral_sub (unit_phase_integrable μ _ (m1 n)) (unit_phase_integrable μ _ (m2 n))]
    congr 1; funext ω
    simp only [phase, mul_sub, ← Complex.exp_add, Complex.ofReal_add, add_mul]
  rw [he]; exact hb

end ProSto.Basics
