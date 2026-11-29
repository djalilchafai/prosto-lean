import ProSto.Markov.SourceLazyKernelPerturbation

/-! The set of invariant measures is unchanged, and lazy kernels with period one
at every state approximate every stochastic kernel in the pointwise topology. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem lazy_kernel_invariant_measures [MeasurableSpace E] [MeasurableSingletonClass E]
    (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y) (hr : ∀ x, ∑' y, K x y=1)
    (e : ℝ) (he : 0≤e) (he' : e<1) :
    let L := lazyRowKernel K (fun _ => e)
    (∀ x y, 0≤L x y) ∧ (∀ x, ∑' y,L x y=1) ∧
    (RealKernelIrreducible K → RealKernelIrreducible L) ∧
    ∀ μ : Measure E, chapterInvariantMeasure (realKernelENN L) μ ↔
      chapterInvariantMeasure (realKernelENN K) μ := by
  intro L
  obtain ⟨nn,row,_,irr⟩ := lazy_row_kernel_stochastic_irreducible K hk hr (fun _ => e) (fun _ => ⟨he,he'⟩)
  refine ⟨nn,row,irr,?_⟩
  intro μ
  let a := ENNReal.ofReal (1-e)
  let b := ENNReal.ofReal e
  have ab : a+b=1 := by rw [←ENNReal.ofReal_add (sub_nonneg.mpr he'.le) he];simp
  have conv (y : E) : (∑' x,realKernelENN L x y * μ {x}) =
      a*(∑' x,realKernelENN K x y * μ {x})+b*μ {y} := by
    calc
      _ = ∑' x, (a*(realKernelENN K x y*μ {x}) + (if x=y then b*μ {y} else 0)) := by
        apply tsum_congr
        intro x
        by_cases eq : x=y
        · subst x
          simp [L,lazyRowKernel,realKernelENN,ENNReal.ofReal_add
            (mul_nonneg (sub_nonneg.mpr he'.le) (hk y y)) he,ENNReal.ofReal_mul (sub_nonneg.mpr he'.le),a,b,add_mul,mul_assoc]
        · simp [L,lazyRowKernel,realKernelENN,eq,ENNReal.ofReal_mul (sub_nonneg.mpr he'.le),a,mul_assoc]
      _ = _ := by rw [ENNReal.tsum_add,← ENNReal.tsum_mul_left];simp
  have split (y : E) : μ {y} = a*μ {y}+b*μ {y} := by rw [←add_mul,ab,one_mul]
  constructor
  · rintro ⟨hne,hf,hL⟩
    refine ⟨hne,hf,fun y => ?_⟩
    have h := (conv y).symm.trans ((hL y).trans (split y))
    have h₁ := (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf y))).mp h
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (sub_pos.mpr he')).ne' ENNReal.ofReal_ne_top).mp h₁
  · rintro ⟨hne,hf,hK⟩
    refine ⟨hne,hf,fun y => ?_⟩
    rw [conv,hK,← split]

theorem lazy_kernel_pointwise_density (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y,K x y=1) :
    Tendsto (fun e : ℝ => lazyRowKernel K (fun _ => e)) (𝓝 0) (𝓝 K) ∧
    K ∈ closure {L : E → E → ℝ | (∀ x y, 0≤L x y) ∧ (∀ x, ∑' y,L x y=1) ∧
      ∀ x, sourceKernelPeriod L x=1} := by
  have tend : Tendsto (fun e : ℝ => lazyRowKernel K (fun _ => e)) (𝓝 0) (𝓝 K) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    by_cases h : x=y
    · subst y
      simpa [lazyRowKernel] using
        (((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id (x:=𝓝 (0:ℝ)))).mul_const (K x x)).add tendsto_id
    · simpa [lazyRowKernel,h] using
        (((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id (x:=𝓝 (0:ℝ)))).mul_const (K x y))
  refine ⟨tend,?_⟩
  have eps := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  apply mem_closure_of_tendsto (tend.comp eps)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let e : ℝ := 1/(n+1)
  have pos : 0<e := by dsimp [e];positivity
  have lt : e<1 := by
    apply (div_lt_one (by positivity : 0<(n:ℝ)+1)).mpr
    have : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨nn,rows,_,_⟩ := lazy_row_kernel_stochastic_irreducible K hk hr (fun _ => e) (fun _ => ⟨pos.le,lt⟩)
  exact ⟨nn,rows,fun x => ((lazy_kernel_and_one_site_aperiodicity K hk hr e pos lt x).1 x).2⟩

end ProSto.Markov
