import ProSto.Poisson.BernoulliPoissonSourceDisjointBlocks
import ProSto.Poisson.OrderStatisticsUniformSimplexVolume

/-!
# Bernoulli increments and uniform order statistics (`ch-poisson.tex` 743–766)

* 743–746: increments of the Bernoulli process `B_0 = 0`, `B_n = Y_1+⋯+Y_n`
  (`Y` iid `Bin(1,p)`) over a nondecreasing integer grid are independent with
  binomial laws. The source index `Y_{i+1}` is the Lean index `Y i`.
* 750–755: actual iid uniform variables on `[0,t]` have joint density
  `t^{-n} 1_{0<t_i<t}`.
* 756–760: almost surely there is a unique permutation sorting them strictly;
  the sorted vector coincides almost surely with `U_σ`, and its law is
  `STU(n,[0,t]) = poissonUniformOrderStatisticLaw n t`.
* 761–763: the law of the sorted vector has density `n!/t^n 1_{0<t_1<⋯<t_n<t}`.
* 764–766: the cube `[0,t]^n` (volume `t^n`) is the disjoint union, up to a
  Lebesgue-null set, of the `n!` images of the strict simplex under the
  coordinate-permutation action of the symmetric group, which are isometries
  preserving Lebesgue measure; hence the simplex has volume `t^n/n!`.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

/-! ## Lines 743–746: Bernoulli process increments -/

/-- `ch-poisson.tex` 743–746. For the Bernoulli process `B_m = ∑_{i<m} Y i`
(so `B_0 = 0`) built on iid `Bin(1,p)` steps, and any nondecreasing grid
`n_0 ≤ ⋯ ≤ n_k`, the increments `B_{n_{j+1}} - B_{n_j}` are independent,
each `Bin(n_{j+1}-n_j, p)`, with joint law the product of these binomials. -/
theorem source_bernoulli_process_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℕ) (hY : ∀ i, Measurable (Y i)) (p : unitInterval)
    (hlaw : ∀ i, HasLaw (Y i) (Ber(1, 0, p)) P) (hind : iIndepFun Y P)
    {k : ℕ} (n : Fin (k+1) → ℕ) (hn : Monotone n) :
    let B : ℕ → Ω → ℕ := fun m ω => ∑ i ∈ Finset.range m, Y i ω
    let D : Fin k → Ω → ℕ := fun j ω => B (n j.succ) ω - B (n j.castSucc) ω
    (∀ ω, B 0 ω = 0) ∧
    iIndepFun D P ∧
    (∀ j, HasLaw (D j) (Bin(n j.succ - n j.castSucc, p)) P) ∧
    HasLaw (fun ω j => D j ω) (Measure.pi (fun j => Bin(n j.succ - n j.castSucc, p))) P := by
  intro B D
  classical
  let s : Fin k → Finset ℕ := fun j => Finset.Ico (n j.castSucc) (n j.succ)
  have hD : ∀ j ω, D j ω = ∑ i ∈ s j, Y i ω := by
    intro j ω
    have hle : n j.castSucc ≤ n j.succ := hn (Fin.castSucc_le_succ j)
    simp only [D, B, s]
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    omega
  have hdis : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have : n i.succ ≤ n j.castSucc := hn (Fin.succ_le_castSucc_iff.mpr h)
      exact Finset.disjoint_left.mpr fun x hx hy => by
        simp only [s, Finset.mem_Ico] at hx hy; omega
    · have : n j.succ ≤ n i.castSucc := hn (Fin.succ_le_castSucc_iff.mpr h)
      exact Finset.disjoint_left.mpr fun x hx hy => by
        simp only [s, Finset.mem_Ico] at hx hy; omega
  have hjoint0 := sourceIidBernoulli_disjoint_blocks_law P Y hY p hlaw hind s hdis
  have hcard : ∀ j, (s j).card = n j.succ - n j.castSucc := fun j => Nat.card_Ico _ _
  have hfun : (fun ω j => D j ω) = fun ω j => ∑ i ∈ s j, Y i ω := by
    funext ω j; exact hD j ω
  have hjoint : HasLaw (fun ω j => D j ω)
      (Measure.pi (fun j => Bin(n j.succ - n j.castSucc, p))) P := by
    rw [hfun]; simpa only [hcard] using hjoint0
  have hDm : ∀ j, Measurable (D j) := fun j => by
    simp only [D, B]; fun_prop
  have hmarg : ∀ j, HasLaw (D j) (Bin(n j.succ - n j.castSucc, p)) P := by
    intro j
    have hev := (measurePreserving_eval
      (fun j => Bin(n j.succ - n j.castSucc, p)) j)
    exact hev.hasLaw.comp hjoint
  refine ⟨fun ω => by simp [B], (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hjoint, hmarg, hjoint⟩

/-! ## Lines 750–755: joint density of iid uniforms -/

/-- `ch-poisson.tex` 750–755. Actual iid uniform variables on `[0,t]`, `t>0`,
have joint law with density `(t_1,…,t_n) ↦ t^{-n} 1_{0<t_1,…,t_n<t}`. -/
theorem source_iid_uniform_vector_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (t : ℝ) (ht : 0 < t) (U : Fin n → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (U i) (ProbabilityTheory.cond volume (Icc 0 t)) P)
    (hind : iIndepFun U P) :
    P.map (fun ω i => U i ω) = volume.withDensity
      (fun w : Fin n → ℝ => ENNReal.ofReal (if ∀ i, 0 < w i ∧ w i < t then 1 / t ^ n else 0)) := by
  have hlaw' : ∀ i, HasLaw (U i) (poissonUniformIntervalLaw t) P := fun i => by
    rw [poissonUniformIntervalLaw_eq_closed]; exact hlaw i
  rw [(hind.hasLaw_pi hlaw').map_eq, poisson_uniform_product_density n t ht]
  have hset : MeasurableSet (Set.univ.pi (fun _ : Fin n => Ioo (0:ℝ) t)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hf : (fun w : Fin n → ℝ => ENNReal.ofReal (if ∀ i, 0 < w i ∧ w i < t then 1 / t ^ n else 0)) =
      (Set.univ.pi (fun _ : Fin n => Ioo (0:ℝ) t)).indicator (fun _ => (ENNReal.ofReal t)⁻¹ ^ n) := by
    funext w
    by_cases hw : ∀ i, 0 < w i ∧ w i < t
    · have hm : w ∈ Set.univ.pi (fun _ : Fin n => Ioo (0:ℝ) t) := by simpa using hw
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw), Set.indicator_of_mem hm, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow ht.le, ENNReal.inv_pow]
    · have hm : w ∉ Set.univ.pi (fun _ : Fin n => Ioo (0:ℝ) t) := by simpa using hw
      rw [ite_eq_right_of_eq_false _ _ (eq_false hw), Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
  rw [hf, withDensity_indicator hset, withDensity_const]

/-! ## Lines 756–763: sorting permutation and the STU law -/

/-- The strict ordered simplex `{0<t_1<⋯<t_n<t}` written literally. -/
def sourceOrderedSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {w | StrictMono w ∧ ∀ i, 0 < w i ∧ w i < t}

theorem sourceOrderedSimplex_eq (n : ℕ) (t : ℝ) :
    sourceOrderedSimplex n t = poissonUniformSimplex n t := by
  ext w; simp [sourceOrderedSimplex, poissonUniformSimplex]

/-- `ch-poisson.tex` 756–760. For actual iid uniforms on `[0,t]`: almost surely
there is a unique permutation `σ` with `U_{σ(1)} < ⋯ < U_{σ(n)}`; almost surely
the sorted vector equals `(U_{σ(i)})_i` for that `σ`; and the law of the sorted
vector is `STU(n,[0,t])`, i.e. `poissonUniformOrderStatisticLaw n t`. -/
theorem source_uniform_sorting_permutation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (t : ℝ) (ht : 0 < t) (U : Fin n → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (U i) (ProbabilityTheory.cond volume (Icc 0 t)) P)
    (hind : iIndepFun U P) :
    (∀ᵐ ω ∂P, ∃! σ : Equiv.Perm (Fin n), StrictMono (fun i => U (σ i) ω)) ∧
    (∀ᵐ ω ∂P, ∀ σ : Equiv.Perm (Fin n), StrictMono (fun i => U (σ i) ω) →
      poissonUniformSort n (fun i => U i ω) = fun i => U (σ i) ω) ∧
    P.map (fun ω => poissonUniformSort n (fun i => U i ω)) =
      poissonUniformOrderStatisticLaw n t := by
  have hlaw' : ∀ i, HasLaw (U i) (poissonUniformIntervalLaw t) P := fun i => by
    rw [poissonUniformIntervalLaw_eq_closed]; exact hlaw i
  let : Fact (0 < t) := ⟨ht⟩
  have hjoint := hind.hasLaw_pi hlaw'
  have hinj : ∀ᵐ ω ∂P, Function.Injective (fun i => U i ω) := by
    have h := poisson_product_coordinates_no_ties n (poissonUniformIntervalLaw t)
    rw [← hjoint.map_eq] at h
    exact ae_of_ae_map hjoint.aemeasurable h
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hinj] with ω hω
    refine ⟨Tuple.sort (fun i => U i ω), poissonUniformSort_strictMono n _ hω, ?_⟩
    intro σ hσ
    exact poisson_strict_order_unique n (fun i => U i ω) σ _ hσ
      (poissonUniformSort_strictMono n _ hω)
  · filter_upwards [hinj] with ω hω σ hσ
    have he := poisson_strict_order_unique n (fun i => U i ω) σ _ hσ
      (poissonUniformSort_strictMono n _ hω)
    simp only [poissonUniformSort, he]
    rfl
  · rw [show (fun ω => poissonUniformSort n (fun i => U i ω)) =
        poissonUniformSort n ∘ (fun ω i => U i ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (poissonUniformSort_measurable n).aemeasurable
        hjoint.aemeasurable, hjoint.map_eq]
    rfl

/-- `ch-poisson.tex` 761–763 (and the refined census unit 748–766). The law of
the sorted vector of actual iid uniforms on `[0,t]` has density
`(t_1,…,t_n) ↦ n!/t^n · 1_{0<t_1<⋯<t_n<t}`. -/
theorem source_uniform_order_statistic_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (t : ℝ) (ht : 0 < t) (U : Fin n → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (U i) (ProbabilityTheory.cond volume (Icc 0 t)) P)
    (hind : iIndepFun U P) :
    P.map (fun ω => poissonUniformSort n (fun i => U i ω)) = volume.withDensity
      (fun w : Fin n → ℝ => ENNReal.ofReal
        (if StrictMono w ∧ ∀ i, 0 < w i ∧ w i < t then (n.factorial : ℝ) / t ^ n else 0)) := by
  rw [(source_uniform_sorting_permutation P n t ht U hlaw hind).2.2,
    poisson_uniform_order_statistic_density n t ht]
  congr 1
  funext w
  rw [poissonUniformOrderDensity]
  by_cases hw : StrictMono w ∧ ∀ i, 0 < w i ∧ w i < t
  · have hm : w ∈ poissonUniformSimplex n t := by
      rw [← sourceOrderedSimplex_eq]; exact hw
    rw [Set.indicator_of_mem hm, ite_eq_left_of_eq_true _ _ (eq_true hw), div_eq_mul_inv,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow ht.le, ENNReal.inv_pow]
  · have hm : w ∉ poissonUniformSimplex n t := by
      rw [← sourceOrderedSimplex_eq]; exact hw
    rw [Set.indicator_of_notMem hm, ite_eq_right_of_eq_false _ _ (eq_false hw), ENNReal.ofReal_zero]

/-! ## Lines 764–766: the cube cut into `n!` isometric pieces -/

/-- Left action of a permutation on coordinates: `(σ • w) i = w (σ⁻¹ i)`. -/
def sourcePermAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w (σ.symm i)

theorem sourcePermAct_isometry {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Isometry (sourcePermAct σ) := by
  intro x y
  simp_rw [edist_pi_def, Finset.sup_univ_eq_iSup, sourcePermAct]
  exact Equiv.iSup_comp (g := fun b => edist (x b) (y b)) σ.symm

theorem sourcePermAct_measurePreserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (sourcePermAct σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ
  convert h using 1
  funext w i
  simp [sourcePermAct, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

theorem sourcePermAct_image {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Set (Fin n → ℝ)) :
    sourcePermAct σ '' S = {w | (fun i => w (σ i)) ∈ S} := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [sourcePermAct] using hv
  · intro hw
    refine ⟨fun i => w (σ i), hw, ?_⟩
    funext i; simp [sourcePermAct]

/-- `ch-poisson.tex` 764–766. The cube `[0,t]^n` has Lebesgue measure `t^n`; the
symmetric group (of cardinality `n!`) acts on it by coordinate permutations,
which are isometries preserving Lebesgue measure; the `n!` images of the
simplex `{0<t_1<⋯<t_n<t}` lie in the cube, are pairwise disjoint, each has
the volume of the simplex, and they cover the cube up to a Lebesgue-null set.
Consequently `n! · vol(simplex) = t^n`. -/
theorem source_cube_chamber_decomposition (n : ℕ) (t : ℝ) (ht : 0 < t) :
    let cube : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Icc 0 t)
    let piece : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
      fun σ => sourcePermAct σ '' sourceOrderedSimplex n t
    volume cube = ENNReal.ofReal t ^ n ∧
    Fintype.card (Equiv.Perm (Fin n)) = n.factorial ∧
    (∀ σ : Equiv.Perm (Fin n), Isometry (sourcePermAct σ) ∧
      MeasurePreserving (sourcePermAct σ) volume volume) ∧
    (∀ σ : Equiv.Perm (Fin n), piece σ ⊆ cube) ∧
    Pairwise (Function.onFun Disjoint piece) ∧
    (∀ σ : Equiv.Perm (Fin n), volume (piece σ) = volume (sourceOrderedSimplex n t)) ∧
    volume (cube \ ⋃ σ, piece σ) = 0 ∧
    (n.factorial : ℝ≥0∞) * volume (sourceOrderedSimplex n t) = ENNReal.ofReal t ^ n := by
  intro cube piece
  have hS : MeasurableSet (sourceOrderedSimplex n t) := by
    rw [sourceOrderedSimplex_eq]; exact poissonUniformSimplex_measurable n t
  have hpiece : ∀ σ, piece σ = {w | (fun i => w (σ i)) ∈ sourceOrderedSimplex n t} :=
    fun σ => sourcePermAct_image σ _
  have hmeasσ : ∀ σ : Equiv.Perm (Fin n), Measurable (fun w : Fin n → ℝ => fun i => w (σ i)) :=
    fun σ => Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hpm : ∀ σ, MeasurableSet (piece σ) := fun σ => by
    rw [hpiece]; exact hmeasσ σ hS
  have hvolpiece : ∀ σ, volume (piece σ) = volume (sourceOrderedSimplex n t) := by
    intro σ
    have hmp := sourcePermAct_measurePreserving σ.symm
    have he : piece σ = sourcePermAct σ.symm ⁻¹' sourceOrderedSimplex n t := by
      rw [hpiece]; ext w; exact Iff.rfl
    rw [he, hmp.measure_preimage hS.nullMeasurableSet]
  have hcube : volume cube = ENNReal.ofReal t ^ n := by
    simp only [cube, volume_pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hsub : ∀ σ, piece σ ⊆ cube := by
    intro σ w hw
    rw [hpiece] at hw
    simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    have := hw.2 (σ.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact ⟨this.1.le, this.2.le⟩
  have hdis : Pairwise (Function.onFun Disjoint piece) := by
    intro σ τ hne
    apply Set.disjoint_left.mpr
    intro w hσ hτ
    rw [hpiece] at hσ hτ
    exact hne (poisson_strict_order_unique n w σ τ hσ.1 hτ.1)
  have hvolS : (n.factorial : ℝ≥0∞) * volume (sourceOrderedSimplex n t) = ENNReal.ofReal t ^ n := by
    rw [sourceOrderedSimplex_eq, orderStatisticsUniform_simplex_volume n t ht]
    have ha0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [ENNReal.mul_div_cancel ha0 (by simp)]
  have hunion : volume (⋃ σ, piece σ) = ENNReal.ofReal t ^ n := by
    rw [measure_iUnion hdis hpm, tsum_fintype]
    simp_rw [hvolpiece]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact hvolS
  have hnull : volume (cube \ ⋃ σ, piece σ) = 0 := by
    rw [measure_sdiff (Set.iUnion_subset hsub) (MeasurableSet.iUnion hpm).nullMeasurableSet
      (by rw [hunion]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top), hcube, hunion, tsub_self]
  exact ⟨hcube, by rw [Fintype.card_perm, Fintype.card_fin],
    fun σ => ⟨sourcePermAct_isometry σ, sourcePermAct_measurePreserving σ⟩,
    hsub, hdis, hvolpiece, hnull, hvolS⟩

end ProSto.Poisson
