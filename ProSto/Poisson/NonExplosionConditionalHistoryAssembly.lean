import ProSto.Poisson.NonExplosionHistoryAtomIntegral
import ProSto.Poisson.NonExplosionHistoryPartitionConditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

set_option linter.style.haveILetI false

/-!
# Conditional Laplace identity from finite embedded-chain histories

Source: `ch-poisson.tex:1519–1525`. The index `i` represents one value of
`(Z₀,…,Zₙ)`, and `fiber i` is its history event. On each positive-probability
fiber, the source's conditional exponential laws and independence feed into
`finite_history_explosion_laplace`. The normalized result is converted to an
atom integral, the integrals are summed over the countable partition, and
uniqueness of conditional expectation gives the AE identity. The model facts
that histories form the stated partition, that the rates are fixed on each
history, and that holding times have the conditional exponential laws and
independence are explicit hypotheses.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson

private noncomputable def selectedFiniteHistoryFiber {Ω κ : Type*}
    (fiber : κ → Set Ω) (J : Set κ) (i : κ) : Set Ω :=
  by classical exact if i ∈ J then fiber i else ∅

/-- The exponential transform produced by the finite-history integral is the
factor written in the source's product. -/
theorem finiteHistoryLaplaceFactor_eq_sourceFactor
    (rate θ : ℝ) (hrate : 0 < rate) :
    rate / (rate + θ) = (1 + θ / rate)⁻¹ := by
  have hrateNe : rate ≠ 0 := ne_of_gt hrate
  field_simp [hrateNe]

/-- A product constant on each countable history fiber is measurable with
respect to the history sigma-algebra. -/
theorem measurable_of_countable_history_constant
    {Ω κ : Type*} (m : MeasurableSpace Ω) [Countable κ]
    (fiber : κ → Set Ω) (hFiberMeas : ∀ i, MeasurableSet[m] (fiber i))
    (hCover : (⋃ i, fiber i) = Set.univ)
    (value : κ → ℝ) (g : Ω → ℝ)
    (hConst : ∀ i ω, ω ∈ fiber i → g ω = value i) : Measurable[m] g := by
  classical
  apply measurable_of_isOpen
  intro s hs
  have hPreimage : g ⁻¹' s = ⋃ i : {i // value i ∈ s}, fiber i.1 := by
    ext ω
    constructor
    · intro hω
      have hω' : ω ∈ ⋃ i, fiber i := by rw [hCover]; simp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω'
      have hvalue : value i ∈ s := by
        rw [← hConst i ω hi]
        exact hω
      exact Set.mem_iUnion.mpr ⟨⟨i, hvalue⟩, hi⟩
    · intro hω
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
      change g ω ∈ s
      rw [hConst i.1 ω hi]
      exact i.2
  rw [hPreimage]
  exact MeasurableSet.iUnion (fun i => hFiberMeas i.1)

/-- Finite-history Laplace transform with only the variables in the source
prefix `Fin (n+1)`. Unlike a full-sequence independence assumption, this
uses exactly the `n+1` conditional laws and their finite-family independence
stated in the course. -/
theorem finite_history_explosion_laplace_prefix
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Set Ω) (hHp : μ H ≠ 0)
    (n : ℕ) (U : Fin (n + 1) → Ω → ℝ) (rate : Fin (n + 1) → ℝ)
    (θ : ℝ) (hθ : 0 < θ) (hrate : ∀ i, 0 < rate i)
    (hLaw : ∀ i, HasLaw (U i) (expMeasure (rate i))
      (finiteHistoryMeasure μ H))
    (hIndep : iIndepFun U (finiteHistoryMeasure μ H)) :
    finiteHistoryIntegral μ H
      (fun ω => Real.exp (-θ * ∑ i, U i ω)) =
        ∏ i, rate i / (rate i + θ) := by
  let ν := finiteHistoryMeasure μ H
  have hHtop : μ H ≠ ∞ := measure_ne_top μ H
  have hnorm : (μ H)⁻¹ * μ H = 1 := ENNReal.inv_mul_cancel hHp hHtop
  have hprob : ν Set.univ = 1 := by
    change finiteHistoryMeasure μ H Set.univ = 1
    simp [finiteHistoryMeasure, Measure.smul_apply, hnorm]
  letI : IsProbabilityMeasure ν := ⟨hprob⟩
  let F : Fin (n + 1) → Ω → ℝ := fun i ω => Real.exp (-θ * U i ω)
  have hUmeas (i : Fin (n + 1)) : AEMeasurable (U i) ν := (hLaw i).aemeasurable
  have hFmeas (i : Fin (n + 1)) : AEMeasurable (F i) ν := by
    exact Real.measurable_exp.comp_aemeasurable
      ((measurable_const.mul measurable_id).comp_aemeasurable (hUmeas i))
  have hFindep : iIndepFun F ν :=
    hIndep.comp (g := fun (_i : Fin (n + 1)) (x : ℝ) => Real.exp (-θ * x))
      (fun _ => by fun_prop)
  have hLaplace (i : Fin (n + 1)) :
      ∫ ω, F i ω ∂ν = rate i / (rate i + θ) := by
    calc
      ∫ ω, F i ω ∂ν = ∫ x, Real.exp (-θ * x) ∂expMeasure (rate i) :=
        (hLaw i).integral_comp (f := fun x : ℝ => Real.exp (-θ * x)) (by fun_prop)
      _ = rate i / (rate i + θ) := integral_exp_neg_mul_expMeasure (hrate i) hθ
  have hprod := hFindep.integral_prod_eq_prod_integral
    (fun i => (hFmeas i).aestronglyMeasurable)
  have hsum (ω : Ω) :
      Real.exp (-θ * ∑ i : Fin (n + 1), U i ω) = ∏ i, F i ω := by
    rw [show -θ * (∑ i : Fin (n + 1), U i ω) =
      ∑ i : Fin (n + 1), (-θ * U i ω) by rw [Finset.mul_sum]]
    rw [Real.exp_sum]
  have hIntegrand :
      (fun ω => Real.exp (-θ * ∑ i : Fin (n + 1), U i ω)) =
        fun ω => ∏ i, F i ω := by
    funext ω
    exact hsum ω
  unfold finiteHistoryIntegral
  rw [ite_eq_right hHp]
  change (∫ ω, Real.exp (-θ * ∑ i : Fin (n + 1), U i ω) ∂ν) = _
  rw [hIntegrand]
  calc
    ∫ ω, (∏ i, F i ω) ∂ν = ∏ i, ∫ ω, F i ω ∂ν := by
      simpa only [Finset.prod_apply] using hprod
    _ = ∏ i, rate i / (rate i + θ) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hLaplace i

/-- The source conditional Laplace identity on a countable history
partition. The conditional laws and independence are assumptions of the
model interface, stated separately for each positive-probability atom; the
formula on an atom is proved by `finite_history_explosion_laplace_prefix`. The
integrability of the two bounded transforms and the history partition facts
are also explicit inputs. -/
theorem nonexpl_condExp_eq_of_finiteHistoryLaws
    {Ω κ : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) (m : MeasurableSpace Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    [Countable κ] (fiber : κ → Set Ω)
    (hFiberMeas : ∀ i, MeasurableSet[m] (fiber i))
    (hDisjoint : Pairwise (Function.onFun Disjoint fiber))
    (hCover : (⋃ i, fiber i) = Set.univ)
    (hGeneration : ∀ s, MeasurableSet[m] s →
      ∃ J : Set κ, s = ⋃ i, selectedFiniteHistoryFiber fiber J i)
    (n : ℕ) (U : Fin (n + 1) → Ω → ℝ)
    (rate : κ → Fin (n + 1) → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (hRate : ∀ i k, 0 < rate i k)
    (hLaw : ∀ i, μ (fiber i) ≠ 0 → ∀ k,
      HasLaw (U k) (expMeasure (rate i k))
        (@finiteHistoryMeasure Ω m₀ μ (fiber i)))
    (hIndep : ∀ i, μ (fiber i) ≠ 0 →
      iIndepFun U (@finiteHistoryMeasure Ω m₀ μ (fiber i)))
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hIntegrand : f = fun ω =>
      Real.exp (-θ * ∑ k : Fin (n + 1), U k ω))
    (hConst : ∀ i ω, ω ∈ fiber i →
      g ω = ∏ k : Fin (n + 1),
        (1 + θ / rate i k)⁻¹) :
    μ[f | m] =ᵐ[μ] g := by
  classical
  have hFiberAmbient (i : κ) : MeasurableSet[m₀] (fiber i) :=
    hm (fiber i) (hFiberMeas i)
  let value : κ → ℝ := fun i =>
    ∏ k : Fin (n + 1), (1 + θ / rate i k)⁻¹
  have hConditional (i : κ) (hi : μ (fiber i) ≠ 0) :
      @finiteHistoryIntegral Ω m₀ μ (fiber i) f = value i := by
    rw [hIntegrand]
    have hFinite : @finiteHistoryIntegral Ω m₀ μ (fiber i)
        (fun ω => Real.exp (-θ * ∑ k : Fin (n + 1), U k ω)) =
          ∏ k : Fin (n + 1), rate i k / (rate i k + θ) := by
      exact @finite_history_explosion_laplace_prefix Ω m₀ μ inferInstance
        (fiber i) hi n U (rate i) θ hθ (hRate i)
        (hLaw i hi) (hIndep i hi)
    calc
      _ = ∏ k : Fin (n + 1), rate i k / (rate i k + θ) := hFinite
      _ = value i := by
        dsimp [value]
        simpa using Finset.prod_congr rfl
          (fun k hk => finiteHistoryLaplaceFactor_eq_sourceFactor (rate i k) θ (hRate i k))
  have hAtomIntegral : ∀ i, ∫ ω in fiber i, f ω ∂μ =
      ∫ ω in fiber i, g ω ∂μ :=
    @history_atom_integral_eq_of_finiteHistoryIntegrals Ω κ m₀ μ inferInstance
      fiber hFiberAmbient
      f g value hConditional (by
        intro i ω hω
        rw [hConst i ω hω])
  have hgConstValue (i : κ) (ω : Ω) (hω : ω ∈ fiber i) : g ω = value i := by
    rw [hConst i ω hω]
  have hgMeas : Measurable[m] g :=
    measurable_of_countable_history_constant m fiber hFiberMeas hCover value g
      hgConstValue
  have hgm : AEStronglyMeasurable[m] g μ := hgMeas.aestronglyMeasurable
  exact condExp_eq_of_countable_history_partition m₀ m μ hm fiber hFiberMeas
    hDisjoint hGeneration f g hf hg hAtomIntegral hgm

end ProSto.Poisson
