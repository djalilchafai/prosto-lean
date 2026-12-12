import ProSto.Markov.CvAperExpFiniFullSourceTheorem

/-! Proof steps of `th:cv-aper-exp-fini`, ch-markov.tex lines 3850–3875:
the independent coupling `Z=(X,Y)` of two chains of kernel `P^r` started at
`δ_x` and `μ`, the lower bound `C ≥ ε²` of its kernel, the literal path-sum
estimate of `P(Z_1≠z_*,…,Z_k≠z_*)`, the laws of `X_k` and `Y_k`, the block
bound, the Euclidean division `n=kr+i`, and the final contraction chain. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

section PathSum
variable {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]

/-- The kernel killed at the point `zs`. -/
def doblinKilledKernel (C : Ξ → Ξ → ℝ≥0∞) (zs : Ξ) (u b : Ξ) : ℝ≥0∞ :=
  if b = zs then 0 else C u b

theorem doblinKilledKernel_row_le (C : Ξ → Ξ → ℝ≥0∞) (hC : ∀ u, ∑' b, C u b = 1)
    (zs : Ξ) (δ : ℝ≥0∞) (hδ : ∀ u, δ ≤ C u zs) (u : Ξ) :
    ∑ b, doblinKilledKernel C zs u b ≤ 1 - δ := by
  have hsplit : ∑ b, C u b = C u zs + ∑ b, doblinKilledKernel C zs u b := by
    have hpt (b : Ξ) : C u b = (if b = zs then C u b else 0) + doblinKilledKernel C zs u b := by
      unfold doblinKilledKernel
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun b _ => hpt b), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' Finset.univ zs (fun b => C u b)]
    simp
  have h1 : ∑ b, C u b = 1 := by rw [← hC u, tsum_fintype]
  rw [h1] at hsplit
  have hfin : C u zs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (by rw [hsplit]; exact le_self_add)
  have : ∑ b, doblinKilledKernel C zs u b = 1 - C u zs :=
    ENNReal.eq_sub_of_add_eq hfin (by rw [add_comm]; exact hsplit.symm)
  rw [this]
  exact tsub_le_tsub_left (hδ u) 1

/-- The killed path weight `ν(a₀) C'(a₀,a₁)⋯C'(a_{k-1},a_k)`. -/
def doblinKilledPathWeight (C : Ξ → Ξ → ℝ≥0∞) (zs : Ξ) (ν : Ξ → ℝ≥0∞) (k : ℕ)
    (a : Fin (k + 1) → Ξ) : ℝ≥0∞ :=
  ν (a 0) * ∏ i : Fin k, doblinKilledKernel C zs (a i.castSucc) (a i.succ)

theorem doblinKilledPathWeight_sum_le (C : Ξ → Ξ → ℝ≥0∞) (hC : ∀ u, ∑' b, C u b = 1)
    (zs : Ξ) (δ : ℝ≥0∞) (hδ : ∀ u, δ ≤ C u zs) (ν : Ξ → ℝ≥0∞) :
    ∀ k : ℕ, ∑ a : Fin (k + 1) → Ξ, doblinKilledPathWeight C zs ν k a ≤ (∑ u, ν u) * (1 - δ) ^ k := by
  intro k
  induction k with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) Ξ).symm.sum_comp]
    simp [doblinKilledPathWeight]
  | succ k ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Ξ)).sum_comp, Fintype.sum_prod_type]
    have hw (b : Ξ) (a : Fin (k + 1) → Ξ) :
        doblinKilledPathWeight C zs ν (k + 1) (Fin.snocEquiv (fun _ : Fin (k + 2) => Ξ) (b, a)) =
          doblinKilledPathWeight C zs ν k a * doblinKilledKernel C zs (a (Fin.last k)) b := by
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, doblinKilledPathWeight]
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
      simp only [h0, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]
    simp_rw [hw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc ∑ a : Fin (k + 1) → Ξ, doblinKilledPathWeight C zs ν k a *
          ∑ b, doblinKilledKernel C zs (a (Fin.last k)) b
        ≤ ∑ a : Fin (k + 1) → Ξ, doblinKilledPathWeight C zs ν k a * (1 - δ) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul' le_rfl
            (doblinKilledKernel_row_le C hC zs δ hδ _))
      _ = (∑ a : Fin (k + 1) → Ξ, doblinKilledPathWeight C zs ν k a) * (1 - δ) := by
          rw [Finset.sum_mul]
      _ ≤ ((∑ u, ν u) * (1 - δ) ^ k) * (1 - δ) := mul_le_mul' ih le_rfl
      _ = (∑ u, ν u) * (1 - δ) ^ (k + 1) := by rw [pow_succ, mul_assoc]

/-- Filtered (literal) path sum equals the killed path sum. -/
theorem doblin_filtered_eq_killed (C : Ξ → Ξ → ℝ≥0∞) (zs : Ξ) (ν : Ξ → ℝ≥0∞) (k : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → Ξ => ∀ i : Fin k, a i.succ ≠ zs),
        ν (a 0) * ∏ i : Fin k, C (a i.castSucc) (a i.succ) =
      ∑ a : Fin (k + 1) → Ξ, doblinKilledPathWeight C zs ν k a := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  unfold doblinKilledPathWeight
  by_cases h : ∀ i : Fin k, a i.succ ≠ zs
  · rw [ite_eq_left h]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [doblinKilledKernel, h i]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [doblinKilledKernel, hi]), mul_zero]

end PathSum

variable {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Line 3853–3854: the coupling kernel `C((x,y),(x',y'))=P^r(x,x')P^r(y,y')`
is bounded below by `ε²`, both for the real matrix and for the actual
ℝ≥0∞ kernel of the coupled process `Z=(X,Y)`. -/
theorem source_doblin_coupling_kernel_min (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑' y, K x y = 1) (r : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hmin : ∀ x y, ε ≤ realKernelPower K r x y) :
    (∀ a b : E × E, ε ^ 2 ≤ realKernelPower K r a.1 b.1 * realKernelPower K r a.2 b.2) ∧
    (∀ a b : E × E, ENNReal.ofReal ε ^ 2 ≤
      independentProductKernel (countableKernelPower (realKernelENN K) r) a b) ∧
    ∀ (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
      (hS : S.transition = countableKernelPower (realKernelENN K) r) (hR : R.transition = S.transition),
      ∀ a b, ENNReal.ofReal ε ^ 2 ≤ (independentProductSourceProcess S R hR).transition a b := by
  have hreal (a b : E × E) : ε ^ 2 ≤ realKernelPower K r a.1 b.1 * realKernelPower K r a.2 b.2 := by
    rw [pow_two]
    exact mul_le_mul (hmin _ _) (hmin _ _) hε0 (hε0.trans (hmin _ _))
  have hpow (x y : E) : countableKernelPower (realKernelENN K) r x y =
      ENNReal.ofReal (realKernelPower K r x y) :=
    (ofReal_realKernelPower_eq_countableKernelPower K hK
      (realKernelPower_bounds_and_convolution_summable K hK hrow).2 r x y).symm
  have henn (a b : E × E) : ENNReal.ofReal ε ^ 2 ≤
      independentProductKernel (countableKernelPower (realKernelENN K) r) a b := by
    unfold independentProductKernel
    rw [hpow, hpow, pow_two]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hmin _ _)) (ENNReal.ofReal_le_ofReal (hmin _ _))
  refine ⟨hreal, henn, ?_⟩
  intro S R hS hR a b
  change _ ≤ independentProductKernel S.transition a b
  rw [hS]
  exact henn a b

omit [Fintype E] [DecidableEq E] in
private theorem history_cyl_measurable (S : SourceMarkovProcess Ω E) (n : ℕ) (a : Fin (n + 1) → E) :
    MeasurableSet {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} := by
  have : {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} =
      ⋂ i : Fin (n + 1), (fun ω => S.trajectory ω i.val) ⁻¹' {a i} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (sourceMarkovProcess_coordinate_measurable S i.val) (measurableSet_singleton _)

/-- Lines 3854–3861, for the actual coupled chain `Z=(X,Y)` with `X` of law
`δ_x` and `Y` of law `μ`, both of kernel `P^r`, and with coupling time
`T_C` = first meeting time: `P(T_C>k) ≤ P(Z_1≠z_*,…,Z_k≠z_*)`, this
probability equals the literal path sum over `y,z_1≠z_*,…,z_k≠z_*` of
`μ(y)C((x,y),z_1)⋯C(z_{k-1},z_k)`, and the sum is `≤ (1-ε²)^k`. -/
theorem source_doblin_coupling_tail_path_sum (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑' y, K x y = 1) (r : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hmin : ∀ x y, ε ≤ realKernelPower K r x y) (x : E) (μ : Measure E) [IsProbabilityMeasure μ]
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (hS : S.transition = countableKernelPower (realKernelENN K) r) (hR : R.transition = S.transition)
    (hSinit : ∀ z, S.initialLaw z = if z = x then 1 else 0) (hRinit : ∀ z, R.initialLaw z = μ {z})
    (k : ℕ) :
    let Z := independentProductSourceProcess S R hR
    let zs : E × E := (x, x)
    (S.measure.prod R.measure) {ω | (k : WithTop ℕ) < independentMeetingTime S R ω} ≤
      Z.measure {ω | ∀ i : Fin k, Z.trajectory ω (i.val + 1) ≠ zs} ∧
    Z.measure {ω | ∀ i : Fin k, Z.trajectory ω (i.val + 1) ≠ zs} =
      ∑ y : E, ∑ a ∈ Finset.univ.filter
          (fun a : Fin (k + 1) → E × E => a 0 = (x, y) ∧ ∀ i : Fin k, a i.succ ≠ zs),
        μ {y} * ∏ i : Fin k, Z.transition (a i.castSucc) (a i.succ) ∧
    Z.measure {ω | ∀ i : Fin k, Z.trajectory ω (i.val + 1) ≠ zs} ≤ ENNReal.ofReal ((1 - ε ^ 2) ^ k) := by
  intro Z zs
  let := S.probability
  let := R.probability
  have hε1 : ε ≤ 1 := (hmin x x).trans ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 r x x).2
  -- inclusion
  have hincl : (S.measure.prod R.measure) {ω | (k : WithTop ℕ) < independentMeetingTime S R ω} ≤
      Z.measure {ω | ∀ i : Fin k, Z.trajectory ω (i.val + 1) ≠ zs} := by
    apply measure_mono
    intro ω hω
    change (k : WithTop ℕ) < sourcePathFirstHit couplingDiagonal (independentProductTrajectory S R ω) at hω
    rw [sourcePathFirstHit_survival] at hω
    intro i hi
    apply hω
    refine ⟨i.val + 1, by omega, ?_⟩
    change independentProductTrajectory S R ω (i.val + 1) = (x, x) at hi
    change (independentProductTrajectory S R ω (i.val + 1)).1 = (independentProductTrajectory S R ω (i.val + 1)).2
    rw [hi]
  -- event as a finite disjoint union of history cylinders
  let F := Finset.univ.filter (fun a : Fin (k + 1) → E × E => ∀ i : Fin k, a i.succ ≠ zs)
  have hset : {ω | ∀ i : Fin k, Z.trajectory ω (i.val + 1) ≠ zs} =
      ⋃ a ∈ F, {ω | ∀ i : Fin (k + 1), Z.trajectory ω i.val = a i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨fun i => Z.trajectory ω i.val, fun i => h i, fun i => rfl⟩
    · rintro ⟨a, ha, hω⟩ i
      have := hω i.succ
      simp only [Fin.val_succ] at this
      rw [this]
      exact ha i
  have hdisj : (F : Set (Fin (k + 1) → E × E)).PairwiseDisjoint
      (fun a => {ω | ∀ i : Fin (k + 1), Z.trajectory ω i.val = a i}) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    exact hab (funext fun i => (ha i).symm.trans (hb i))
  have hmeas := measure_biUnion_finset (μ := Z.measure) hdisj (fun a _ => history_cyl_measurable Z k a)
  have hprefix (a : Fin (k + 1) → E × E) :
      Z.measure {ω | ∀ i : Fin (k + 1), Z.trajectory ω i.val = a i} =
        Z.initialLaw (a 0) * ∏ i : Fin k, Z.transition (a i.castSucc) (a i.succ) :=
    sourceMarkovProcess_prefix_probability Z k a
  have hev : Z.measure {ω | ∀ i : Fin k, Z.trajectory ω (i.val + 1) ≠ zs} =
      ∑ a ∈ F, Z.initialLaw (a 0) * ∏ i : Fin k, Z.transition (a i.castSucc) (a i.succ) := by
    rw [hset, hmeas]
    exact Finset.sum_congr rfl (fun a _ => hprefix a)
  have hinit (a0 : E × E) : Z.initialLaw a0 = if a0.1 = x then μ {a0.2} else 0 := by
    change S.initialLaw a0.1 * R.initialLaw a0.2 = _
    rw [hSinit, hRinit]
    split_ifs <;> simp
  refine ⟨hincl, ?_, ?_⟩
  · rw [hev]
    simp only [F, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hP : ∀ i : Fin k, a i.succ ≠ zs
    · have hc (y : E) : (a 0 = (x, y) ∧ ∀ i : Fin k, a i.succ ≠ zs) ↔ ((a 0).1 = x ∧ y = (a 0).2) := by
        rw [and_iff_left hP, Prod.ext_iff]
        exact and_congr Iff.rfl eq_comm
      simp only [hc, ite_and, hinit]
      by_cases hu : (a 0).1 = x
      · simp [hu]
        intro i hi
        exact absurd hi (hP i)
      · simp [hu]
    · simp [hP]
  · rw [hev]
    have hδ : ∀ u, ENNReal.ofReal ε ^ 2 ≤ Z.transition u zs :=
      fun u => (source_doblin_coupling_kernel_min K hK hrow r ε hε0 hmin).2.2 S R hS hR u zs
    have hb := doblinKilledPathWeight_sum_le Z.transition
      (fun u => Z.transition_row_sum u) zs (ENNReal.ofReal ε ^ 2) hδ Z.initialLaw k
    rw [← doblin_filtered_eq_killed] at hb
    have hsum : ∑ u, Z.initialLaw u = 1 := by rw [← Z.initialLaw_sum, tsum_fintype]
    rw [hsum, one_mul] at hb
    refine hb.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr (pow_le_one₀ hε0 hε1)),
      ENNReal.ofReal_sub _ (sq_nonneg ε), ENNReal.ofReal_one, ENNReal.ofReal_pow hε0]

/-- Lines 3862–3867: `Loi(Y_k)=μP^{kr}=μ`, `Loi(X_k)=δ_xP^{kr}=P^{kr}(x,·)`,
the coupling inequality of `th:cv-aper` `d(Loi X_k, Loi Y_k) ≤ P(T_C>k)`, and
`d_VT(P^{kr}(x,·),μ) ≤ (1-ε²)^k`. -/
theorem source_doblin_block_laws_and_bound (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑' y, K x y = 1) (r : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hmin : ∀ x y, ε ≤ realKernelPower K r x y) (x : E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hInv : InvariantENNWeight (realKernelENN K) (fun z => μ {z}))
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (hS : S.transition = countableKernelPower (realKernelENN K) r) (hR : R.transition = S.transition)
    (hSinit : ∀ z, S.initialLaw z = if z = x then 1 else 0) (hRinit : ∀ z, R.initialLaw z = μ {z})
    (k : ℕ) :
    Measure.map (fun ω => R.trajectory ω k) R.measure = μ ∧
    Measure.map (fun ω => S.trajectory ω k) S.measure =
      transitionRowMeasure (countableKernelPower (realKernelENN K) (k * r)) x ∧
    ProSto.Appendices.sourceTotalVariation
      (Measure.map (fun ω => S.trajectory ω k) S.measure)
      (Measure.map (fun ω => R.trajectory ω k) R.measure) ≤
      ((S.measure.prod R.measure) {ω | (k : WithTop ℕ) < independentMeetingTime S R ω}).toReal ∧
    ProSto.Appendices.sourceTotalVariation
      (transitionRowMeasure (countableKernelPower (realKernelENN K) (k * r)) x) μ ≤ (1 - ε ^ 2) ^ k := by
  have hε1 : ε ≤ 1 := (hmin x x).trans ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 r x x).2
  have hY : Measure.map (fun ω => R.trajectory ω k) R.measure = μ := by
    rw [sourceMarkov_timeLaw_eq_kernelLawMeasure R μ hRinit k, hR, hS,
      sourceKernelLawMeasure_power_sampled, sourceKernelLawMeasure_invariant _ μ hInv]
  have hX : Measure.map (fun ω => S.trajectory ω k) S.measure =
      transitionRowMeasure (countableKernelPower (realKernelENN K) (k * r)) x := by
    rw [sourceMarkov_timeLaw_eq_kernelLawMeasure S (Measure.dirac x) (fun z => by
        rw [hSinit, Measure.dirac_apply]
        by_cases h : z = x
        · subst h; simp [Set.indicator]
        · have h' : ¬ x = z := fun e => h e.symm
          simp [h, h', Set.indicator]) k, hS,
      sourceKernelLawMeasure_power_sampled, sourceKernelLawMeasure_dirac_row, Nat.mul_comm]
  refine ⟨hY, hX, independentMeeting_totalVariation_bound S R hR k, ?_⟩
  have hb := finiteKernel_positive_block_geometric_bound K hK hrow r ε hε0 hε1 hmin μ inferInstance hInv
    (Measure.dirac x) inferInstance x k
  rwa [sourceKernelLawMeasure_dirac_row, Nat.mul_comm] at hb

/-- Line 3868–3869: every integer `n` is `n=kr+i` with `k=⌊n/r⌋` and `0≤i<r`. -/
theorem source_doblin_euclidean_division (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    n = (n / r) * r + n % r ∧ n % r < r ∧ ⌊(n : ℝ) / r⌋₊ = n / r := by
  refine ⟨(Nat.div_add_mod' n r).symm, Nat.mod_lt n (by omega), Nat.floor_div_eq_div n r⟩

/-- Lines 3870–3875: `d_VT(P^n(x,·),μ) = d_VT(P^{kr}(x,·)P^i,μ) ≤
d_VT(P^{kr}(x,·),μ) ≤ (1-ε²)^{⌊n/r⌋}` with `k=⌊n/r⌋`, `i=n-kr`. -/
theorem source_doblin_final_contraction_chain (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑' y, K x y = 1) (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hmin : ∀ x y, ε ≤ realKernelPower K r x y) (x : E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hInv : InvariantENNWeight (realKernelENN K) (fun z => μ {z})) (n : ℕ) :
    let Q := realKernelENN K
    let k := ⌊(n : ℝ) / r⌋₊
    let i := n - k * r
    ProSto.Appendices.sourceTotalVariation (transitionRowMeasure (countableKernelPower Q n) x) μ =
      ProSto.Appendices.sourceTotalVariation
        (sourceKernelLawMeasure Q (transitionRowMeasure (countableKernelPower Q (k * r)) x) i) μ ∧
    ProSto.Appendices.sourceTotalVariation
        (sourceKernelLawMeasure Q (transitionRowMeasure (countableKernelPower Q (k * r)) x) i) μ ≤
      ProSto.Appendices.sourceTotalVariation (transitionRowMeasure (countableKernelPower Q (k * r)) x) μ ∧
    ProSto.Appendices.sourceTotalVariation (transitionRowMeasure (countableKernelPower Q (k * r)) x) μ ≤
      (1 - ε ^ 2) ^ ⌊(n : ℝ) / r⌋₊ := by
  intro Q k i
  have hε1 : ε ≤ 1 := (hmin x x).trans ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 r x x).2
  have hk : k = n / r := Nat.floor_div_eq_div n r
  have hn : k * r + i = n := by
    have := Nat.div_mul_le_self n r
    dsimp [i]; rw [hk]; omega
  have hrows := sourcePeriodENN_rows K hK hrow
  refine ⟨?_, ?_, ?_⟩
  · rw [← sourceKernelLawMeasure_dirac_row, ← sourceKernelLawMeasure_dirac_row,
      sourceKernelLawMeasure_compose, hn]
  · have hη : IsProbabilityMeasure (transitionRowMeasure (countableKernelPower Q (k * r)) x) :=
      transitionRowMeasure_isProbability _ (sourceKernelPower_row_sum _ hrows _) x
    have hc := finiteSourceKernelLawMeasure_TV_contraction K hK hrow
      (transitionRowMeasure (countableKernelPower Q (k * r)) x) μ hη inferInstance i
    rwa [sourceKernelLawMeasure_invariant _ μ hInv] at hc
  · have hb := finiteKernel_positive_block_geometric_bound K hK hrow r ε hε0 hε1 hmin μ inferInstance hInv
      (Measure.dirac x) inferInstance x k
    rwa [sourceKernelLawMeasure_dirac_row, Nat.mul_comm] at hb

end ProSto.Markov
