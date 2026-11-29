import ProSto.Markov.SourceDiscreteJumpMarginals
import ProSto.Markov.SourceGreenGeneratorInverse
import ProSto.Markov.SourceMarginalForwardEquation

/-! Positive geometric waiting times, jump counts, and the forward-difference generator
of the discrete semigroup, Markov lines 1170–1179. -/

open MeasureTheory ProbabilityTheory Filter ProSto.Poisson
open scoped ENNReal ProbabilityTheory Topology
noncomputable section
namespace ProSto.Markov

/-- The positive geometric law as an explicit weighted sum of atoms, with finite mean 1/p.
The atom numbered n+1 has exactly n preceding failed trials. -/
theorem positive_geometric_series_and_mean (p : unitInterval) (hp : 0 < (p : ℝ)) :
    let G := (geometricMeasure p).map Nat.succ
    G = Measure.sum (fun n : ℕ => ENNReal.ofReal (((1-(p : ℝ))^n)*(p : ℝ)) • Measure.dirac (n+1)) ∧
    Integrable (fun n : ℕ => (n : ℝ)) G ∧ (∫ n : ℕ, (n : ℝ) ∂G) = 1/(p : ℝ) := by
  let G := (geometricMeasure p).map Nat.succ
  have hp0 : p ≠ 0 := fun he => hp.ne' (congrArg Subtype.val he)
  refine ⟨?_, ?_⟩
  · rw [geometricMeasure_eq hp0, Measure.map_sum (measurable_of_countable Nat.succ).aemeasurable]
    congr 1
    funext n
    rw [Measure.map_smul _ (measurable_of_countable Nat.succ).aemeasurable, Measure.map_dirac' (measurable_of_countable Nat.succ) n]
  · have hn : ‖1 - (p : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.prop.2)]
      linarith
    have hseries := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left (p : ℝ)
    have hmean : (∫ n : ℕ, (n : ℝ) ∂G) = 1/(p : ℝ) := by
      rw [show G = _ from rfl, integral_map (measurable_of_countable Nat.succ).aemeasurable
        (measurable_of_countable (fun n : ℕ => (n : ℝ))).aestronglyMeasurable,
        integral_geometricMeasure hp0]
      calc
        _ = ∑' n : ℕ, (p : ℝ) * (((n+1).choose 1 : ℕ) * (1-(p : ℝ))^n) := by
          apply tsum_congr
          intro n
          simp [smul_eq_mul, mul_comm, mul_left_comm]
        _ = _ := hseries.tsum_eq.trans (by
          rw [sub_sub_cancel]
          field_simp)
    refine ⟨?_,hmean⟩
    by_contra hi
    rw [integral_undef hi] at hmean
    exact (one_div_pos.mpr hp).ne' hmean.symm

/-- A jump covers 1/(1−P(x,x)) ordinary steps on average. This quantity grows
strictly with a nonabsorbing diagonal and tends to infinity as that diagonal approaches one. -/
theorem discrete_jump_mean_steps {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E)
    (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) (hx : S.transition x x < 1) :
    (∫ ω, (discreteJumpHolding S n ω : ℝ) ∂S.measure[|discreteJumpEndpoint S n x]) =
      1/(1-(S.transition x x).toReal) ∧
    StrictMonoOn (fun q : ℝ => 1/(1-q)) (Set.Iio 1) ∧
    Tendsto (fun q : ℝ => 1/(1-q)) (𝓝[<] 1) atTop := by
  let p := sourceCtmcExitSuccess S.transition S.transition_row_sum x
  have hpp : 0 < (p : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum x hx))
  have hD := (discrete_jump_nonabsorbing_laws S n x hp hx).2.2.1
  refine ⟨(hD.integral_comp (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable).trans
    (positive_geometric_series_and_mean p hpp).2.2, ?_, ?_⟩
  · intro a ha b hb hab
    exact one_div_lt_one_div_of_lt (sub_pos.mpr hb) (sub_lt_sub_left hab 1)
  · have hh : Tendsto (fun q : ℝ => 1-q) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, (eventually_mem_nhdsWithin : ∀ᶠ q in 𝓝[<] (1 : ℝ), q ∈ Set.Iio 1).mono (fun q hq => show (0 : ℝ) < 1-q from sub_pos.mpr hq)⟩
      have hc : Continuous (fun q : ℝ => 1-q) := continuous_const.sub continuous_id
      simpa only [sub_self] using (hc.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    rw [show (fun q : ℝ => 1/(1-q)) = (fun q : ℝ => 1-q)⁻¹ by funext q; exact one_div _]
    exact hh.inv_tendsto_nhdsGT_zero

/-- When every diagonal is at least q, across N ordinary updates the expected
number of actual state changes is at most N(1−q), for every initial distribution. -/
theorem discrete_jump_expected_change_count {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E)
    (q : ℝ≥0∞) (hq : ∀ x, q ≤ S.transition x x) (N : ℕ) :
    (∫⁻ ω, (sourceCtmcChangeCount (S.trajectory ω) N : ℝ≥0∞) ∂S.measure) ≤ N * (1-q) := by
  classical
  let := S.probability
  have step (k : ℕ) : S.measure {ω | S.trajectory ω (k+1) ≠ S.trajectory ω k} ≤ 1-q := by
    let A := fun x : E => {ω | S.trajectory ω k = x}
    let D := fun x : E => {ω | S.trajectory ω k = x ∧ S.trajectory ω (k+1) = x}
    have mA (x : E) : MeasurableSet (A x) := sourceMarkovProcess_coordinate_measurable S k (measurableSet_singleton x)
    have mD (x : E) : MeasurableSet (D x) := (mA x).inter (sourceMarkovProcess_coordinate_measurable S (k+1) (measurableSet_singleton x))
    have disA : Pairwise (Function.onFun Disjoint A) := by
      intro x y h
      exact Set.disjoint_left.mpr (fun ω h₁ h₂ => h (h₁.symm.trans h₂))
    have disD : Pairwise (Function.onFun Disjoint D) := by
      intro x y h
      exact (disA h).mono (fun _ hd => hd.1) (fun _ hd => hd.1)
    have hu : (⋃ x, A x) = Set.univ := by ext ω; simp [A]
    have total : ∑' x, S.measure (A x) = 1 := by rw [← measure_iUnion disA mA, hu, measure_univ]
    have cover : (⋃ x, D x) = {ω | S.trajectory ω (k+1) = S.trajectory ω k} := by ext ω; simp [D]
    have hd : q ≤ S.measure {ω | S.trajectory ω (k+1) = S.trajectory ω k} := by
      rw [← cover, measure_iUnion disD mD]
      calc
        q = ∑' x, q * S.measure (A x) := by rw [ENNReal.tsum_mul_left,total,mul_one]
        _ ≤ _ := ENNReal.tsum_le_tsum fun x => by
          rw [show S.measure (D x) = _ from sourceMarkovProcess_adjacent_joint S k x x]
          exact mul_le_mul_left (hq x) _
    change S.measure {ω | S.trajectory ω (k+1) = S.trajectory ω k}ᶜ ≤ _
    rw [measure_compl (cover ▸ MeasurableSet.iUnion mD) (measure_ne_top _ _), measure_univ]
    exact tsub_le_tsub_left hd _
  induction N with
  | zero => simp
  | succ k ih =>
    let A := {ω | S.trajectory ω (k+1) ≠ S.trajectory ω k}
    have mA : MeasurableSet A := (measurableSet_eq_fun (sourceMarkovProcess_coordinate_measurable S (k+1))
      (sourceMarkovProcess_coordinate_measurable S k)).compl
    have hcount (ω : Ω) : (sourceCtmcChangeCount (S.trajectory ω) (k+1) : ℝ≥0∞) =
        (sourceCtmcChangeCount (S.trajectory ω) k : ℝ≥0∞) + A.indicator (fun _ => 1) ω := by
      rw [sourceCtmcChangeCount_succ]
      by_cases h : S.trajectory ω (k+1) = S.trajectory ω k <;> simp [A, Set.indicator, h]
    rw [lintegral_congr hcount, lintegral_add_right _ (measurable_const.indicator mA),
      lintegral_indicator_const mA _, one_mul, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (step k)

/-- Both signed matrix products converge entrywise to the forward difference of Pⁿ. -/
theorem discrete_generator_semigroup_forward_difference {E : Type*} [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (n : ℕ) (x y : E) :
    let p (k : ℕ) (a b : E) := (countableKernelPower K k a b).toReal
    HasSum (fun z => greenGeneratorEntry K x z * p n z y) (p (n+1) x y - p n x y) ∧
      HasSum (fun z => p n x z * greenGeneratorEntry K z y) (p (n+1) x y - p n x y) := by
  have hl := congrFun (congrFun (greenCountableKernelPower_add K 1 n) x) y
  have he : countableKernelComp K (countableKernelPower K n) x y = countableKernelPower K (n+1) x y := by
    simpa only [Nat.one_add, show countableKernelPower K 1 = K from
      funext fun a => funext fun b => countableKernelPower_one K a b] using hl.symm
  have hf : (∑' z, K x z * countableKernelPower K n z y) ≠ ⊤ := by
    change countableKernelComp K (countableKernelPower K n) x y ≠ ⊤
    rw [he]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (countableKernelPower_le_one K hK (n+1) x y)
  have hr := (ENNReal.summable_toReal hf).hasSum
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf)] at hr
  change HasSum _ (countableKernelComp K (countableKernelPower K n) x y).toReal at hr
  rw [he] at hr
  have idrow := hasSum_ite_eq' x (countableKernelPower K n x y).toReal
  refine ⟨?_, (source_kernel_discrete_generator K hK).2 n x y⟩
  apply (hr.sub idrow).congr_fun
  intro z
  by_cases hz : x = z <;> simp [greenGeneratorEntry, hz, ENNReal.toReal_mul, sub_mul]

end ProSto.Markov
