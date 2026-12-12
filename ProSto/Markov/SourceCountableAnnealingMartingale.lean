import ProSto.Markov.SourceCountableAnnealingEpochs

/-! A martingale proof for a prescribed starting distribution on a countable state space. -/
open Filter MeasureTheory ProbabilityTheory Set ProSto.Appendices
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]

set_option maxHeartbeats 800000 in
/-- Strictly increasing inverse temperatures and deterministic holding times yield
almost sure minimization at all sufficiently late observation epochs. -/
theorem countable_metropolis_martingale_annealing (V : E → ℝ) (base : ℝ) (hb : 0 < base)
    (finite : Summable fun x => Real.exp (-(base * V x))) (R : E → E → ℝ)
    (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (support : ∀ x y, R x y = 0 ↔ R y x = 0) (irr : RealKernelIrreducible R)
    (aper : ∀ x, sourceKernelPeriod R x = 1) (initial : ProbabilityMeasure E) (lower : ℕ → ℕ) :
    let K := fun (b : ℝ) => mhHastingsEntry (fun x => (gibbsMeasure (fun y => b * V y)).real {x}) R
    ∃ (β : ℕ → ℝ) (L : ℕ → ℕ), StrictMono β ∧ Tendsto β atTop atTop ∧
      (∀ k, base ≤ β k ∧ 0 < L k ∧ lower k ≤ L k) ∧
      ∃ P : ProbabilityMeasure (ℕ → E), (P : Measure (ℕ → E)).map (fun ω => ω 0) = initial ∧
      (∀ k, condDistrib (fun ω : ℕ → E => ω (k+1)) (Preorder.frestrictLe k) (P : Measure _)
        =ᵐ[(P : Measure (ℕ → E)).map (Preorder.frestrictLe k)]
          Kernel.ofFunOfCountable (fun h : Finset.Iic k → E =>
            sourceKernelLawMeasure (realKernelENN (K (β k))) (Measure.dirac (h ⟨k,Finset.mem_Iic.mpr le_rfl⟩)) (L k))) ∧
      ∀ᵐ ω ∂(P : Measure (ℕ → E)), ∀ᶠ k in atTop, ∀ y, V (ω k) ≤ V y := by
  classical
  intro K
  obtain ⟨z,M,nz,mem,least,pm,conv,_⟩ := gibbs_low_temperature_uniform_limit V base hb finite
  let A := (M : Set E)ᶜ
  let μ (t : ℝ) := gibbsMeasure (fun x => t * V x)
  let temp (n : ℕ) := (n : ℝ) + base
  have toInf : Tendsto temp atTop atTop := tendsto_atTop_add_const_right _ base tendsto_natCast_atTop_atTop
  have cold : Tendsto (fun n => (μ (temp n)).real A) atTop (𝓝 0) := by
    simpa [A,μ,Function.comp_def] using (conv A).comp toInf
  let ε (k : ℕ) := (1/2 : ℝ)^k
  have ep (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  choose T hT using fun k => eventually_atTop.mp (cold.eventually_lt_const (ep k))
  let idx (k : ℕ) := k + 1 + ∑ i ∈ Finset.range (k+1), T i
  have inc : StrictMono idx := strictMono_nat_of_lt_succ (fun k => by simp [idx,Finset.sum_range_succ];omega)
  let β k := temp (idx k)
  have grow : Tendsto β atTop atTop := toInf.comp inc.tendsto_atTop
  have atBase k : base ≤ β k := by dsimp [β,temp]; linarith [Nat.cast_nonneg (α := ℝ) (idx k)]
  have bad k : (μ (β k)).real A < ε k := by
    apply hT k
    have h := Finset.single_le_sum (s:=Finset.range (k+1)) (f:=T) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ k)
    dsimp [idx];omega
  obtain ⟨_,L,ν,_,_,init,length,step,close,_,_⟩ := countable_metropolis_slow_plateau_annealing
    V base hb finite β atBase grow ε ep (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    R nr rows support irr aper initial lower
  have pos (k : ℕ) (x : E) : 0 < (μ (β k)).real {x} := by
    have dom y : Real.exp (-(β k * V y)) ≤ Real.exp (-((β k-base)*V z)) * Real.exp (-(base*V y)) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (least y) (sub_nonneg.mpr (atBase k))
      nlinarith
    exact ((gibbs_probability_and_atoms _ (Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) dom
      (finite.mul_left _))).2.2 x).2
  let Q (k : ℕ) (x : E) : ProbabilityMeasure E :=
    ⟨sourceKernelLawMeasure (realKernelENN (K (β k))) (Measure.dirac x) (L k),
      sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows _ (fun i j =>
        (mhHastingsEntry_stochastic_row _ R (pos k) nr rows i).1 j) (fun i =>
        (mhHastingsEntry_stochastic_row _ R (pos k) nr rows i).2.2)) _ inferInstance _⟩
  have mix k y : (ν (k+1) : Measure E) {y} = ∑' x, (ν k : Measure E) {x} * (Q k x : Measure E) {y} := by
    rw [step k,sourceKernelLawMeasure_singleton]
    apply tsum_congr; intro x
    congr 1
    change _ = sourceKernelLawMeasure _ (Measure.dirac x) _ {y}
    rw [sourceKernelLawMeasure_singleton]
    rw [tsum_eq_single x (fun j hj => by simp [Ne.symm hj])]
    simp [K]
  obtain ⟨P,law,hist⟩ := countable_epoch_path_realization ν Q mix
  have risk k : ((P : Measure (ℕ → E)).map (fun ω => ω (k+1))).real A ≤ 2*ε k := by
    rw [law]
    let := pm (β k) (atBase k)
    have h1 := countable_annealing_event_bound (ν (k+1)) (μ (β k)) A
    have h2 := (close k).le
    beta_reduce at h2
    have h := h1.trans h2
    linarith [(abs_le.mp h).2,bad k]
  have sum : Summable (fun k => 2*ε k) := (summable_geometric_of_abs_lt_one
    (r := (1/2 : ℝ)) (by norm_num)).mul_left _
  have success := countable_epoch_martingale_minimizers (P : Measure _) (M : Set E) _ sum risk
  refine ⟨β,L,fun i j hij => ?_,grow,fun k => ⟨atBase k,length k⟩,P,(law 0).trans (congrArg Subtype.val init),hist,?_⟩
  · dsimp [β,temp];exact add_lt_add_left (Nat.cast_lt.mpr (inc hij)) _
  · filter_upwards [success] with ω hω
    filter_upwards [hω] with k hk y
    rw [(mem _).mp hk]
    exact least y
end ProSto.Markov
