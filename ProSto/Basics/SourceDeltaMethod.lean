import ProSto.Basics.DeltaMethodHigherOrderTaylor
import ProSto.Basics.SourceSlutskyCorollaries

/-! ch-rappels.tex lines 627–656: the delta method (first and higher order)
and the steps of its proof. Convergence in law is Mathlib's
`TendstoInDistribution`; the limit `Z ∼ L` lives on an arbitrary probability
space `(Ω', ν)` (taking `Ω' = ℝ`, `ν = L`, `Z = id` gives the source's
"`Loi(f'(b)Z)` où `Z ∼ L`" verbatim). The `Xₙ` are random variables on one
probability space `(Ω, P)`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

section transfer
variable {Ω₁ Ω₂ Ω₃ Ω₄ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
  [MeasurableSpace Ω₄] [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
  {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
  {ν₁ : Measure Ω₃} [IsProbabilityMeasure ν₁] {ν₂ : Measure Ω₄} [IsProbabilityMeasure ν₂]

/-- Convergence in law only depends on the laws of the variables and of the limit. -/
theorem tendstoInDistribution_of_laws {X : ℕ → Ω₁ → E} {X' : ℕ → Ω₂ → E} {Z : Ω₃ → E}
    {Z' : Ω₄ → E} (h : TendstoInDistribution X atTop Z (fun _ => μ₁) ν₁)
    (hX' : ∀ n, AEMeasurable (X' n) μ₂) (hZ' : AEMeasurable Z' ν₂)
    (hl : ∀ n, μ₁.map (X n) = μ₂.map (X' n)) (hlz : ν₁.map Z = ν₂.map Z') :
    TendstoInDistribution X' atTop Z' (fun _ => μ₂) ν₂ := by
  refine ⟨hX', hZ', ?_⟩
  have h1 : (fun n => (μ₂.map (X' n)).toProbabilityMeasure) =
      fun n => (μ₁.map (X n)).toProbabilityMeasure := funext fun n =>
    (Measure.toProbabilityMeasure_inj _ _).2 (hl n).symm
  have h2 : (ν₂.map Z').toProbabilityMeasure = (ν₁.map Z).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).2 hlz.symm
  rw [h1, h2]; exact h.tendsto

omit [TopologicalSpace E] [OpensMeasurableSpace E] [IsProbabilityMeasure μ₁] in
theorem map_prod_comp_fst (U : Ω₁ → E) (hU : AEMeasurable U μ₁) :
    (μ₁.prod ν₁).map (fun p => U p.1) = μ₁.map U := by
  have hfst : (μ₁.prod ν₁).map Prod.fst = μ₁ := by simp [Measure.map_fst_prod]
  change (μ₁.prod ν₁).map (U ∘ Prod.fst) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hfst]; exact hU) measurable_fst.aemeasurable,
    hfst]

omit [TopologicalSpace E] [OpensMeasurableSpace E] in
theorem map_prod_comp_snd (U : Ω₃ → E) (hU : AEMeasurable U ν₁) :
    (μ₁.prod ν₁).map (fun p => U p.2) = ν₁.map U := by
  have hsnd : (μ₁.prod ν₁).map Prod.snd = ν₁ := by simp [Measure.map_snd_prod]
  change (μ₁.prod ν₁).map (U ∘ Prod.snd) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hsnd]; exact hU) measurable_snd.aemeasurable,
    hsnd]

end transfer

/-- Lines 646–647 (footnote): the smallest point realizing the mean-value
equality is a measurable selector. For `f ∈ C¹`, the map
`(x,b) ↦ minimalMeanValuePoint f x b` is Borel measurable, lies between `x`
and `b`, satisfies `f x − f b = f'(y)(x − b)`, and is the least such point. -/
theorem source_delta_measurable_mean_value_selector (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    Measurable (fun p : ℝ × ℝ => minimalMeanValuePoint f p.1 p.2) ∧
    ∀ x b : ℝ, (min x b ≤ minimalMeanValuePoint f x b ∧
      minimalMeanValuePoint f x b ≤ max x b ∧
      f x - f b = deriv f (minimalMeanValuePoint f x b) * (x - b)) ∧
      ∀ z, min x b ≤ z → z ≤ max x b → f x - f b = deriv f z * (x - b) →
        minimalMeanValuePoint f x b ≤ z := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  exact ⟨measurable_minimalMeanValuePoint f hd hf.continuous hc, fun x b =>
    ⟨minimalMeanValuePoint_spec f hd hc x b, fun z h1 h2 h3 =>
      minimalMeanValuePoint_isLeast f hd hc x b z h1 h2 h3⟩⟩

/-- Lines 646–656, the chain of the first-order proof with
`Yₙ = minimalMeanValuePoint f Xₙ bₙ`:
(1) `f(Xₙ) − f(bₙ) = f'(Yₙ)(Xₙ − bₙ)` with `Yₙ` between `Xₙ` and `bₙ`;
(2) `Xₙ − bₙ → 0` in probability; (3) `Yₙ → b` in probability;
(4) `f'(Yₙ) → f'(b)` in probability; (5) Slutsky then gives
`aₙ(f(Xₙ) − f(bₙ)) → f'(b) Z` in law. -/
theorem source_delta_first_order_proof_chain {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (a bs : ℕ → ℝ) (b : ℝ)
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, Measurable (X n))
    (ha : Tendsto a atTop atTop) (hb : Tendsto bs atTop (𝓝 b))
    (hU : TendstoInDistribution (fun n ω => a n * (X n ω - bs n)) atTop Z (fun _ => P) ν) :
    let Y := fun n ω => minimalMeanValuePoint f (X n ω) (bs n)
    (∀ n ω, min (X n ω) (bs n) ≤ Y n ω ∧ Y n ω ≤ max (X n ω) (bs n) ∧
      f (X n ω) - f (bs n) = deriv f (Y n ω) * (X n ω - bs n)) ∧
    TendstoInMeasure P (fun n ω => X n ω - bs n) atTop (fun _ => 0) ∧
    TendstoInMeasure P Y atTop (fun _ => b) ∧
    TendstoInMeasure P (fun n ω => deriv f (Y n ω)) atTop (fun _ => deriv f b) ∧
    TendstoInDistribution (fun n ω => a n * (f (X n ω) - f (bs n))) atTop
      (fun ω => deriv f b * Z ω) (fun _ => P) ν := by
  intro Y
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hsel := source_delta_measurable_mean_value_selector f hf
  have hY : ∀ n, Measurable (Y n) := fun n => by
    have h : Measurable ((fun p : ℝ × ℝ => minimalMeanValuePoint f p.1 p.2) ∘
        fun ω => (X n ω, bs n)) :=
      hsel.1.comp ((hX n).prodMk (measurable_const (a := bs n)))
    exact h
  have h1 : ∀ n ω, min (X n ω) (bs n) ≤ Y n ω ∧ Y n ω ≤ max (X n ω) (bs n) ∧
      f (X n ω) - f (bs n) = deriv f (Y n ω) * (X n ω - bs n) := fun n ω =>
    (hsel.2 (X n ω) (bs n)).1
  -- (2) Slutsky with the deterministic factor `aₙ⁻¹ → 0`.
  have hinv : TendstoInMeasure P (fun n (_ : Ω) => (a n)⁻¹) atTop (fun _ => (0:ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_inv_atTop_zero.comp ha)
  have hprod := hU.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hinv (fun _ => aemeasurable_const)
  have hzero := source_tendstoInMeasure_of_law_ae_const _ _ 0
    (ae_of_all _ fun ω => by simp) hprod
  have h2 : TendstoInMeasure P (fun n ω => X n ω - bs n) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist] at hzero ⊢
    intro ε hε
    refine (hzero ε hε).congr' ?_
    filter_upwards [ha.eventually_ne_atTop 0] with n hn
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq]
    rw [show a n * (X n ω - bs n) * (a n)⁻¹ = X n ω - bs n by field_simp]
  have h2' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ dist (X n ω) (bs n)}) atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_dist] at h2
    intro ε hε
    simpa [Real.dist_eq] using h2 ε hε
  have hbetween : ∀ n ω, min (X n ω) (bs n) ≤ Y n ω ∧ Y n ω ≤ max (X n ω) (bs n) :=
    fun n ω => ⟨(h1 n ω).1, (h1 n ω).2.1⟩
  have h3 : TendstoInMeasure P Y atTop (fun _ => b) := by
    rw [tendstoInMeasure_iff_dist]
    exact intermediate_point_tendstoInMeasure P X Y bs b hbetween h2' hb
  have h4 : TendstoInMeasure P (fun n ω => deriv f (Y n ω)) atTop (fun _ => deriv f b) := by
    rw [tendstoInMeasure_iff_dist]
    exact intermediate_derivative_tendstoInMeasure P X Y bs b hbetween h2' hb hY (deriv f)
      hc.measurable hc.continuousAt
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h5 := hU.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) h4
    (fun n => (hc.measurable.comp (hY n)).aemeasurable)
  refine h5.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [(h1 n ω).2.2]; ring

/-- Lines 627–634, first-order delta method: if `aₙ(Xₙ − bₙ) → L` in law with
deterministic `aₙ → ∞`, `bₙ → b`, then for `f ∈ C¹(ℝ,ℝ)`,
`aₙ(f(Xₙ) − f(bₙ)) → Loi(f'(b) Z)` where `Z ∼ L`. -/
theorem source_delta_first_order {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (a bs : ℕ → ℝ) (b : ℝ)
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, Measurable (X n))
    (ha : Tendsto a atTop atTop) (hb : Tendsto bs atTop (𝓝 b))
    (hU : TendstoInDistribution (fun n ω => a n * (X n ω - bs n)) atTop Z (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => a n * (f (X n ω) - f (bs n))) atTop
      (fun ω => deriv f b * Z ω) (fun _ => P) ν :=
  (source_delta_first_order_proof_chain P ν f hf a bs b X Z hX ha hb hU).2.2.2.2

/-- Lines 635–641, higher-order delta method: if moreover `f ∈ Cᵐ`, `m ≥ 1`,
`aₙ(bₙ − b) → 0` and `f⁽ᵏ⁾(b) = 0` for `1 ≤ k ≤ m−1`, then
`aₙᵐ(f(Xₙ) − f(bₙ)) → Loi(f⁽ᵐ⁾(b)/m! Zᵐ)` where `Z ∼ L`.
Transferred from the accepted same-space `deltaMethod_higherOrder` through
the product space `Ω × Ω'`. -/
theorem source_delta_higher_order {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ) (hf : ContDiff ℝ m f)
    (a bs : ℕ → ℝ) (b : ℝ)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → iteratedDeriv k f b = 0)
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, Measurable (X n))
    (ha : Tendsto a atTop atTop) (hb : Tendsto bs atTop (𝓝 b))
    (hcenter : Tendsto (fun n => a n * (bs n - b)) atTop (𝓝 0))
    (hU : TendstoInDistribution (fun n ω => a n * (X n ω - bs n)) atTop Z (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => a n ^ m * (f (X n ω) - f (bs n))) atTop
      (fun ω => iteratedDeriv m f b / (m.factorial : ℝ) * Z ω ^ m) (fun _ => P) ν := by
  have hZ := hU.aemeasurable_limit
  have hUm : ∀ n, AEMeasurable (fun ω => a n * (X n ω - bs n)) P := fun n =>
    (measurable_const.mul ((hX n).sub measurable_const)).aemeasurable
  have hVm : ∀ n, AEMeasurable (fun ω => a n ^ m * (f (X n ω) - f (bs n))) P := fun n =>
    (measurable_const.mul ((hf.continuous.measurable.comp (hX n)).sub measurable_const)).aemeasurable
  let g : ℝ → ℝ := fun z => iteratedDeriv m f b / (m.factorial : ℝ) * z ^ m
  have hg : Measurable g := by fun_prop
  -- Move to the product space `Ω × Ω'`.
  have hU' : TendstoInDistribution (fun n (p : Ω × Ω') => a n * (X n p.1 - bs n)) atTop
      (fun p : Ω × Ω' => Z p.2) (fun _ => P.prod ν) (P.prod ν) :=
    tendstoInDistribution_of_laws hU
      (fun n => (hUm n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      (hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      (fun n => (map_prod_comp_fst _ (hUm n)).symm) (map_prod_comp_snd _ hZ).symm
  have hh := deltaMethod_higherOrder (P.prod ν) m hm f hf a bs b
    (fun k hk1 hk2 => hvanish k hk1 (by omega)) (fun n p => X n p.1) (fun p => Z p.2)
    ha hb (fun n => (hX n).comp measurable_fst) hU' hcenter
  refine tendstoInDistribution_of_laws hh hVm (hg.comp_aemeasurable hZ)
    (fun n => map_prod_comp_fst (ν₁ := ν) _ (hVm n)) ?_
  exact map_prod_comp_snd (μ₁ := P) (fun ω => g (Z ω)) (hg.comp_aemeasurable hZ)

end ProSto.Basics
