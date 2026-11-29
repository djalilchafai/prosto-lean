import ProSto.Poisson.SourcePpsCharacterizationClauses
import ProSto.Poisson.BernoulliPoissonSourceDisjointBlocks
import ProSto.Poisson.SourceNegativeBinomialGammaMixture
import ProSto.Poisson.SourcePoissonizedChain

/-!
# Thinning: the Bernoulli compound Poisson process is a `PPS(0,pλ)`

Source: `ch-poisson.tex`, example `ppc` (lines 1227–1233) and the remark after
lemma `mix-gam-negbin` (lines 1398–1405).

* Bernoulli process of parameter `p ∈ [0,1]`: `Z_n = Y_0 + ⋯ + Y_{n-1}` with `(Y_j)` iid
  `Bin(1,p) = Ber(1,0,p)` (the source index `ε_{j+1}` is the Lean index `Y j`), so that
  `η^{*n} = Bin(n,p)` is the law of `Z_n` (`sourceThinPath_hasLaw`).
* `N` is a `PPS(0,λ)` in the project's literal sense `PpsSourceCounting P N λ`, independent of
  the process `Z` (`IndepFun (fun ω m => Z_m ω) N P`), with `N_t` measurable for `t ≥ 0`.
* Conclusion for the whole process `t ↦ Z_{N_t}` (not only its one-dimensional marginals):
  independent increments over every grid `0 ≤ t_0 ≤ ⋯ ≤ t_n`, of laws
  `Poi(pλ(t_{i+1}-t_i))` (`PpsSourcePoissonIncrements … (p λ)`), hence for `p > 0` a
  `PPS(0,pλ)` in the counting sense (iid `Exp(pλ)` spacings, by theorem `pps-carac`),
  and for `p = 0` the a.s. null process (the degenerate `PPS(0,0)`).
* Proof: given the increments `V` of `N` on the grid (independent `Poi(λΔt_i)`, independent of
  `Y`), the increments of `Z_{N_t}` are the sums of `Y` over the consecutive disjoint blocks
  of lengths `V_i`, whose conditional joint law is `⊗ Bin(V_i,p)`; the Poisson–binomial
  mixture `∑_d Poi(r){d} Bin(d,p){k} = Poi(pr){k}` factorizes over the coordinates.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Start of the `i`-th block: `v_0 + ⋯ + v_{i-1}`. -/
def sourceThinStart {n : ℕ} (v : Fin n → ℕ) (i : ℕ) : ℕ :=
  ∑ l ∈ Finset.range i, (if h : l < n then v ⟨l, h⟩ else 0)

/-- The `i`-th block `[v_0+⋯+v_{i-1}, v_0+⋯+v_i)`. -/
def sourceThinBlock {n : ℕ} (v : Fin n → ℕ) (i : Fin n) : Finset ℕ :=
  Finset.Ico (sourceThinStart v i) (sourceThinStart v (i + 1))

theorem sourceThinStart_succ {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    sourceThinStart v (i + 1) = sourceThinStart v i + v i := by
  simp [sourceThinStart, Finset.sum_range_succ, i.isLt]

theorem sourceThinStart_mono {n : ℕ} (v : Fin n → ℕ) : Monotone (sourceThinStart v) := by
  intro a b hab
  unfold sourceThinStart
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem sourceThinBlock_card {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    (sourceThinBlock v i).card = v i := by
  simp [sourceThinBlock, sourceThinStart_succ]

theorem sourceThinBlock_disjoint {n : ℕ} (v : Fin n → ℕ) :
    Pairwise (fun i j => Disjoint (sourceThinBlock v i) (sourceThinBlock v j)) := by
  have key : ∀ i j : Fin n, i < j → Disjoint (sourceThinBlock v i) (sourceThinBlock v j) := by
    intro i j hij
    have : sourceThinStart v (i + 1) ≤ sourceThinStart v j :=
      sourceThinStart_mono v (Nat.succ_le_of_lt hij)
    exact Finset.disjoint_left.mpr fun x hx hy => by
      simp only [sourceThinBlock, Finset.mem_Ico] at hx hy; omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- Block sums `F(y,v)_i = ∑_{j ∈ block_i(v)} y_j`. -/
def sourceThinBlockSums {n : ℕ} (q : (ℕ → ℕ) × (Fin n → ℕ)) : Fin n → ℕ :=
  fun i => ∑ j ∈ sourceThinBlock q.2 i, q.1 j

theorem measurable_sourceThinBlockSums (n : ℕ) :
    Measurable (sourceThinBlockSums (n := n)) := by
  apply measurable_from_prod_countable_left
  intro v
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_sum (sourceThinBlock v i)
    (fun j _ => measurable_pi_apply (X := fun _ : ℕ => ℕ) j)

theorem sourceThinBlockSums_eq {n : ℕ} (y : ℕ → ℕ) (v : Fin n → ℕ) (i : Fin n) :
    sourceThinBlockSums (y, v) i =
      (∑ j ∈ Finset.range (sourceThinStart v (i + 1)), y j) -
        ∑ j ∈ Finset.range (sourceThinStart v i), y j := by
  have hle : sourceThinStart v i ≤ sourceThinStart v (i + 1) :=
    sourceThinStart_mono v (Nat.le_succ (i : ℕ))
  simp only [sourceThinBlockSums, sourceThinBlock]
  rw [← Finset.sum_range_add_sum_Ico _ hle, Nat.add_sub_cancel_left]

/-- Poisson–binomial mixture: `∑_d Poi(r){d} Bin(d,p){k} = Poi(pr){k}`. -/
theorem source_poisson_binomial_mixture (r : ℝ≥0) (p : unitInterval) (k : ℕ) :
    HasSum (fun d : ℕ => (Real.exp (-(r:ℝ)) * (r:ℝ) ^ d / (d.factorial : ℝ)) *
        ((d.choose k : ℝ) * (p:ℝ) ^ k * (1 - (p:ℝ)) ^ (d - k)))
      (Real.exp (-((p:ℝ) * r)) * ((p:ℝ) * r) ^ k / (k.factorial : ℝ)) := by
  set q : ℝ := 1 - (p:ℝ) with hq
  have hexp := NormedSpace.expSeries_div_hasSum_exp ((r:ℝ) * q)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have h2 := hexp.mul_left (Real.exp (-(r:ℝ)) * ((p:ℝ) * r) ^ k / (k.factorial : ℝ))
  rw [← hasSum_nat_add_iff' k]
  have hz : ∑ i ∈ Finset.range k, (Real.exp (-(r:ℝ)) * (r:ℝ) ^ i / (i.factorial : ℝ)) *
        ((i.choose k : ℝ) * (p:ℝ) ^ k * (1 - (p:ℝ)) ^ (i - k)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]
    simp
  rw [hz, sub_zero]
  convert h2 using 1
  · funext m
    rw [Nat.add_sub_cancel, Nat.cast_choose ℝ (Nat.le_add_left k m), Nat.add_sub_cancel]
    have h1 : ((m + k).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h4 : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [mul_pow, mul_pow, pow_add]
    ring
  · rw [show -((p:ℝ) * r) = -(r:ℝ) + r * q by rw [hq]; ring, Real.exp_add]
    ring

/-- Real form: `∫ Bin(d,p){k} dPoi(r)(d) = Poi(pr){k}`. -/
theorem source_integral_binomial_poisson (r : ℝ≥0) (p : unitInterval) (k : ℕ) :
    ∫ d, (Bin(d, p)).real {k} ∂(poissonMeasure r) =
      (poissonMeasure (Real.toNNReal ((p : ℝ) * r))).real {k} := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := unitInterval.nonneg p
  rw [integral_poissonMeasure, poissonMeasure_real_singleton,
    Real.coe_toNNReal ((p : ℝ) * r) (mul_nonneg hp0 r.2)]
  simp_rw [binomial_real_singleton, smul_eq_mul]
  exact (source_poisson_binomial_mixture r p k).tsum_eq


theorem sourceHasLaw_preimage {α : Type*} [MeasurableSpace α] {P : Measure Ω} {X : Ω → α}
    {μ : Measure α} (hX : HasLaw X μ P) {s : Set α} (hs : MeasurableSet s) :
    P (X ⁻¹' s) = μ s := by
  rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hs]

/-- The Bernoulli path `Z_m = Y_0 + ⋯ + Y_{m-1}` (source `Z_m = ε_1 + ⋯ + ε_m`). -/
def sourceThinPath (Y : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) : ℕ := ∑ j ∈ Finset.range m, Y j ω

/-- The compound process `t ↦ Z_{N_t}`. -/
def sourceThinned (Y : ℕ → Ω → ℕ) (N : Ω → ℝ → ℕ) : Ω → ℝ → ℕ :=
  fun ω t => sourceThinPath Y (N ω t) ω

theorem measurable_sourceThinned (Y : ℕ → Ω → ℕ) (hY : ∀ i, Measurable (Y i))
    (N : Ω → ℝ → ℕ) (t : ℝ) (hNt : Measurable (fun ω => N ω t)) :
    Measurable (fun ω => sourceThinned Y N ω t) := by
  have hF : Measurable (fun q : (ℕ → ℕ) × ℕ => ∑ j ∈ Finset.range q.2, q.1 j) := by
    apply measurable_from_prod_countable_left
    intro m
    exact Finset.measurable_sum (Finset.range m)
      (fun j _ => measurable_pi_apply (X := fun _ : ℕ => ℕ) j)
  have hW : Measurable (fun ω j => Y j ω) := measurable_pi_iff.mpr hY
  exact hF.comp (hW.prodMk hNt)

theorem sourceThin_joint_law_zero_grid
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℕ) (hY : ∀ i, Measurable (Y i))
    (p : unitInterval) (hlaw : ∀ i, HasLaw (Y i) (Ber(1, 0, p)) P) (hind : iIndepFun Y P)
    (N : Ω → ℝ → ℕ) (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (rate : ℝ) (hr : 0 ≤ rate) (hII : PpsSourcePoissonIncrements P N rate)
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hWN : IndepFun (fun ω j => Y j ω) N P)
    (n : ℕ) (time : Fin (n + 1) → ℝ) (h0 : time 0 = 0) (hnn : ∀ i, 0 ≤ time i)
    (hgrid : ∀ i : Fin n, time i.castSucc ≤ time i.succ) :
    HasLaw (fun ω (i : Fin n) =>
        sourceThinned Y N ω (time i.succ) - sourceThinned Y N ω (time i.castSucc))
      (Measure.pi fun i : Fin n =>
        poissonMeasure (Real.toNNReal ((p : ℝ) * rate * (time i.succ - time i.castSucc)))) P := by
  classical
  set W : Ω → ℕ → ℕ := fun ω j => Y j ω with hWdef
  set V : Ω → Fin n → ℕ := fun ω i => N ω (time i.succ) - N ω (time i.castSucc) with hVdef
  have hWm : Measurable W := measurable_pi_iff.mpr hY
  have hVm : Measurable V :=
    measurable_pi_iff.mpr fun i => (hN _ (hnn _)).sub (hN _ (hnn _))
  have hg : Measurable (fun f : ℝ → ℕ => fun i : Fin n => f (time i.succ) - f (time i.castSucc)) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hWV : IndepFun W V P := hWN.comp measurable_id hg
  have hVlaw : HasLaw V (Measure.pi fun i : Fin n =>
      poissonMeasure (Real.toNNReal (rate * (time i.succ - time i.castSucc)))) P :=
    (source_pps_poisson_increments_clause P N rate).2 hII n time hnn hgrid
  -- the increments of `Z_{N_t}` are the block sums of `Y` over the blocks cut by `V`
  have hae : ∀ᵐ ω ∂P, (fun i : Fin n =>
      sourceThinned Y N ω (time i.succ) - sourceThinned Y N ω (time i.castSucc)) =
        sourceThinBlockSums (W ω, V ω) := by
    filter_upwards [hzero, hmono] with ω hz hm
    have hNi : ∀ i : Fin (n + 1), N ω (time i) = sourceThinStart (V ω) i := by
      intro i
      induction i using Fin.induction with
      | zero => simp [h0, hz, sourceThinStart]
      | succ i ih =>
        rw [Fin.val_castSucc] at ih
        rw [Fin.val_succ, sourceThinStart_succ, ← ih]
        have hle := hm _ _ (hnn i.castSucc) (hgrid i)
        simp only [hVdef]
        omega
    funext i
    rw [sourceThinBlockSums_eq]
    simp only [sourceThinned, sourceThinPath, hNi, Fin.val_succ, Fin.val_castSucc, hWdef]
  have hFm := measurable_sourceThinBlockSums n
  have hFWV : Measurable (fun ω => sourceThinBlockSums (W ω, V ω)) := hFm.comp (hWm.prodMk hVm)
  set μV : Measure (Fin n → ℕ) := Measure.pi fun i : Fin n =>
      poissonMeasure (Real.toNNReal (rate * (time i.succ - time i.castSucc))) with hμV
  have hpt : ∀ k : Fin n → ℕ, P {ω | sourceThinBlockSums (W ω, V ω) = k} =
      ENNReal.ofReal (∏ i, (poissonMeasure
        (Real.toNNReal ((p:ℝ) * rate * (time i.succ - time i.castSucc)))).real {k i}) := by
    intro k
    have hset : {ω | sourceThinBlockSums (W ω, V ω) = k} =
        ⋃ v : Fin n → ℕ, (V ⁻¹' {v} ∩ W ⁻¹' {w | sourceThinBlockSums (w, v) = k}) := by
      ext ω; simp
    have hmeasB : ∀ v, MeasurableSet {w : ℕ → ℕ | sourceThinBlockSums (w, v) = k} := fun v =>
      (hFm.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton k)
    rw [hset, measure_iUnion]
    rotate_left
    · intro v v' hvv'
      exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        ((Set.disjoint_singleton.mpr hvv').preimage V)
    · intro v
      exact (hVm (measurableSet_singleton v)).inter (hWm (hmeasB v))
    have hterm : ∀ v : Fin n → ℕ, P (V ⁻¹' {v} ∩ W ⁻¹' {w | sourceThinBlockSums (w, v) = k}) =
        ENNReal.ofReal (∏ i, (Bin(v i, p)).real {k i}) * μV {v} := by
      intro v
      rw [Set.inter_comm, hWV.measure_inter_preimage_eq_mul _ _ (hmeasB v)
        (measurableSet_singleton v)]
      congr 1
      · have hb := sourceIidBernoulli_disjoint_blocks_law P Y hY p hlaw hind
          (sourceThinBlock v) (sourceThinBlock_disjoint v)
        have hpre : W ⁻¹' {w | sourceThinBlockSums (w, v) = k} =
            (fun ω j => ∑ i ∈ sourceThinBlock v j, Y i ω) ⁻¹' {k} := rfl
        rw [hpre, sourceHasLaw_preimage hb (measurableSet_singleton k), ← Set.univ_pi_singleton,
          Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => measureReal_nonneg)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [sourceThinBlock_card, ofReal_measureReal]
      · exact sourceHasLaw_preimage hVlaw (measurableSet_singleton v)
    simp_rw [hterm]
    rw [← lintegral_countable']
    have hint : Integrable (fun v : Fin n → ℕ => ∏ i, (Bin(v i, p)).real {k i}) μV := by
      refine Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => measureReal_nonneg)]
      exact Finset.prod_le_one₀ (fun i _ => measureReal_nonneg) (fun i _ => measureReal_le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun v => Finset.prod_nonneg fun i _ => measureReal_nonneg)]
    congr 1
    rw [hμV, integral_fintype_prod_eq_prod (f := fun i d => (Bin(d, p)).real {k i})]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [source_integral_binomial_poisson]
    have hd : 0 ≤ time i.succ - time i.castSucc := sub_nonneg.mpr (hgrid i)
    rw [Real.coe_toNNReal _ (mul_nonneg hr hd), ← mul_assoc]
  have hΔae : AEMeasurable (fun ω (i : Fin n) =>
      sourceThinned Y N ω (time i.succ) - sourceThinned Y N ω (time i.castSucc)) P :=
    hFWV.aemeasurable.congr (hae.mono fun ω h => h.symm)
  refine ⟨hΔae, ?_⟩
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply_of_aemeasurable hΔae (measurableSet_singleton k)]
  have hev : (fun ω (i : Fin n) =>
      sourceThinned Y N ω (time i.succ) - sourceThinned Y N ω (time i.castSucc)) ⁻¹' {k}
        =ᵐ[P] {ω | sourceThinBlockSums (W ω, V ω) = k} := by
    filter_upwards [hae] with ω h
    change ((fun i : Fin n => sourceThinned Y N ω (time i.succ) -
      sourceThinned Y N ω (time i.castSucc)) ∈ ({k} : Set (Fin n → ℕ))) =
        (sourceThinBlockSums (W ω, V ω) = k)
    rw [h]; rfl
  rw [measure_congr hev, hpt k, ← Set.univ_pi_singleton, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => measureReal_nonneg)]
  exact Finset.prod_congr rfl fun i _ => ofReal_measureReal

/-- Every grid (not necessarily starting at `0`): the increments of `Z_{N_t}` are independent,
with laws `Poi(pλ(t_{i+1}-t_i))`. -/
theorem sourceThin_grid_increments
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℕ) (hY : ∀ i, Measurable (Y i))
    (p : unitInterval) (hlaw : ∀ i, HasLaw (Y i) (Ber(1, 0, p)) P) (hind : iIndepFun Y P)
    (N : Ω → ℝ → ℕ) (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (rate : ℝ) (hr : 0 ≤ rate) (hII : PpsSourcePoissonIncrements P N rate)
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hWN : IndepFun (fun ω j => Y j ω) N P)
    (n : ℕ) (time : Fin (n + 1) → ℝ) (hnn : ∀ i, 0 ≤ time i)
    (hgrid : ∀ i : Fin n, time i.castSucc ≤ time i.succ) :
    iIndepFun (fun i : Fin n => fun ω =>
        sourceThinned Y N ω (time i.succ) - sourceThinned Y N ω (time i.castSucc)) P ∧
    ∀ i : Fin n, HasLaw (fun ω =>
        sourceThinned Y N ω (time i.succ) - sourceThinned Y N ω (time i.castSucc))
      (poissonMeasure (Real.toNNReal ((p : ℝ) * rate * (time i.succ - time i.castSucc)))) P := by
  set time' : Fin (n + 2) → ℝ := Fin.cons 0 time with htime'
  have hnn' : ∀ i, 0 ≤ time' i := by
    intro i
    induction i using Fin.cases with
    | zero => simp [htime']
    | succ j => simpa [htime'] using hnn j
  have hgrid' : ∀ i : Fin (n + 1), time' i.castSucc ≤ time' i.succ := by
    intro i
    induction i using Fin.cases with
    | zero => simpa [htime'] using hnn 0
    | succ j =>
      have := hgrid j
      simpa [htime', ← Fin.succ_castSucc] using this
  have hJ := sourceThin_joint_law_zero_grid P Y hY p hlaw hind N hN rate hr hII hzero hmono hWN
    (n + 1) time' (by simp [htime']) hnn' hgrid'
  have hmarg : ∀ j : Fin (n + 1), HasLaw (fun ω =>
      sourceThinned Y N ω (time' j.succ) - sourceThinned Y N ω (time' j.castSucc))
      (poissonMeasure (Real.toNNReal ((p : ℝ) * rate * (time' j.succ - time' j.castSucc)))) P :=
    fun j => (measurePreserving_eval (fun j : Fin (n + 1) => poissonMeasure
      (Real.toNNReal ((p : ℝ) * rate * (time' j.succ - time' j.castSucc)))) j).hasLaw.comp hJ
  have hind' := (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hJ
  have hcs : ∀ i : Fin n, time' i.succ.castSucc = time i.castSucc := by
    intro i; simp [htime']
  have hss : ∀ i : Fin n, time' i.succ.succ = time i.succ := by
    intro i; simp [htime']
  refine ⟨?_, fun i => ?_⟩
  · have := iIndepFun.precomp (Fin.succ_injective n) hind'
    convert this using 2 with i
    simp only [hcs, hss]
  · have := hmarg i.succ
    simp only [hcs, hss] at this
    exact this

/-- Path properties of a `PPS(0,λ)` (counting definition): almost surely `N_0 = 0`, the path
is nondecreasing on `ℝ_+` and right-locally constant at every `t ≥ 0`. -/
theorem sourcePps_counting_paths (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hI : PpsSourceCounting P N rate) :
    (∀ᵐ ω ∂P, N ω 0 = 0) ∧
    (∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ᶠ u in nhdsWithin t (Set.Ici t), N ω u = N ω t) := by
  obtain ⟨E, hE, hlaw, hind, hrep⟩ := hI
  have hgood := sourcePoisson_clock_good_ae P E rate hr hlaw hind
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hrep, hgood] with ω hω hg
    rw [hω 0 le_rfl]; exact sourcePoissonCount_zero _ hg.1 hg.2
  · filter_upwards [hrep, hgood] with ω hω hg s t hs hst
    rw [hω s hs, hω t (hs.trans hst)]
    exact sourcePoissonCount_mono _ s t hs hst hg.1 hg.2
  · filter_upwards [hrep] with ω hω t ht
    obtain ⟨b, hb, hconst⟩ := sourcePoissonCount_rightLocallyConstant (fun i => E i ω) t
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb), self_mem_nhdsWithin] with u hu htu
    rw [hω u (ht.trans htu), hω t ht]
    exact hconst u htu hu

/-- `η^{*m} = Bin(m,p)`: the Bernoulli path `Z_m` has law `Bin(m,p)`. -/
theorem sourceThinPath_hasLaw (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℕ)
    (hY : ∀ i, Measurable (Y i)) (p : unitInterval)
    (hlaw : ∀ i, HasLaw (Y i) (Ber(1, 0, p)) P) (hind : iIndepFun Y P) (m : ℕ) :
    HasLaw (sourceThinPath Y m) (Bin(m, p)) P := by
  have hb := sourceIidBernoulli_disjoint_blocks_law P Y hY p hlaw hind
    (fun _ : Fin 1 => Finset.range m) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have := (measurePreserving_eval (fun _ : Fin 1 => Bin((Finset.range m).card, p)) 0).hasLaw.comp hb
  simp only [Finset.card_range] at this
  exact this

/-- `ch-poisson.tex` 1229–1232 (example `ppc`, Bernoulli case) and 1402–1405: let
`(Z_n)` be a Bernoulli process of parameter `p ∈ [0,1]` (`Z_n = Y_0+⋯+Y_{n-1}`, `Y` iid
`Bin(1,p)`), and `N` a `PPS(0,λ)` independent of `Z`. Then `η^{*n} = Bin(n,p)` (law of `Z_n`),
and the whole process `t ↦ Z_{N_t}` has independent increments with laws
`Poi(pλ(t-s))`; when `p > 0` it is a `PPS(0,pλ)` in the counting sense (iid `Exp(pλ)`
interarrival times), and when `p = 0` it is almost surely identically `0` (the degenerate
`PPS(0,0)`). -/
theorem source_bernoulli_compound_poisson_pps
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℕ) (hY : ∀ i, Measurable (Y i))
    (p : unitInterval) (hlaw : ∀ i, HasLaw (Y i) (Ber(1, 0, p)) P) (hind : iIndepFun Y P)
    (N : Ω → ℝ → ℕ) (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (rate : ℝ) (hr : 0 < rate) (hpps : PpsSourceCounting P N rate)
    (hZN : IndepFun (fun ω m => sourceThinPath Y m ω) N P) :
    (∀ m, HasLaw (sourceThinPath Y m) (Bin(m, p)) P) ∧
    PpsSourcePoissonIncrements P (sourceThinned Y N) ((p : ℝ) * rate) ∧
    (0 < (p : ℝ) → PpsSourceCounting P (sourceThinned Y N) ((p : ℝ) * rate)) ∧
    ((p : ℝ) = 0 → ∀ᵐ ω ∂P, ∀ t : ℝ, sourceThinned Y N ω t = 0) := by
  obtain ⟨hz, hm, hc⟩ := sourcePps_counting_paths P N rate hr hpps
  have hII := pps_source_counting_implies_poisson_increments P N rate hr hpps
  have hgm : Measurable (fun z : ℕ → ℕ => fun j => z (j + 1) - z j) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hWeq : (fun ω j => Y j ω) =
      (fun z : ℕ → ℕ => fun j => z (j + 1) - z j) ∘ (fun ω m => sourceThinPath Y m ω) := by
    funext ω j
    simp [sourceThinPath, Finset.sum_range_succ]
  have hWN : IndepFun (fun ω j => Y j ω) N P := by
    rw [hWeq]; exact hZN.comp hgm measurable_id
  have hgrid := sourceThin_grid_increments P Y hY p hlaw hind N hN rate hr.le hII hz hm hWN
  have hIIX : PpsSourcePoissonIncrements P (sourceThinned Y N) ((p : ℝ) * rate) := by
    refine ⟨fun n time hnn hg => (hgrid n time hnn hg).1, fun s t hs hst => ?_⟩
    have h1 := (hgrid 1 ![s, t] (by intro i; fin_cases i <;> simp [hs, hs.trans hst])
      (by intro i; fin_cases i; simpa using hst)).2 0
    simpa using h1
  refine ⟨sourceThinPath_hasLaw P Y hY p hlaw hind, hIIX, fun hp => ?_, fun hp => ?_⟩
  · have hXm : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => sourceThinned Y N ω t) :=
      fun t ht => measurable_sourceThinned Y hY N t (hN t ht)
    have hX0 : ∀ᵐ ω ∂P, sourceThinned Y N ω 0 = 0 := by
      filter_upwards [hz] with ω h
      simp [sourceThinned, sourceThinPath, h]
    have hXmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        sourceThinned Y N ω s ≤ sourceThinned Y N ω t := by
      filter_upwards [hm] with ω h s t hs hst
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (h s t hs hst))
    have hXcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        ContinuousWithinAt (sourceThinned Y N ω) (Set.Ici t) t := by
      filter_upwards [hc] with ω h t ht
      exact tendsto_const_nhds.congr' ((h t ht).mono fun u hu => by
        simp [sourceThinned, hu])
    exact ((source_pps_carac P (sourceThinned Y N) hXm hX0 hXmono hXcont
      ((p : ℝ) * rate) (mul_pos hp hr)).out 1 2).mpr hIIX
  · have hZ0 : ∀ m, ∀ᵐ ω ∂P, sourceThinPath Y m ω = 0 := by
      intro m
      have hb := sourceThinPath_hasLaw P Y hY p hlaw hind m
      have h1 : Bin(m, p) {0} = 1 := by
        rw [binomial_singleton, hp]; simp
      have h2 : Bin(m, p) ({0}ᶜ : Set ℕ) = 0 := by
        rw [prob_compl_eq_zero_iff (measurableSet_singleton 0)]; exact h1
      have h3 : P (sourceThinPath Y m ⁻¹' ({0}ᶜ : Set ℕ)) = 0 := by
        rw [sourceHasLaw_preimage hb (measurableSet_singleton 0).compl]; exact h2
      rw [ae_iff]
      exact h3
    filter_upwards [ae_all_iff.mpr hZ0] with ω h t
    exact h (N ω t)

/-- `ch-poisson.tex` 1398–1405: (a) if `Y ∼ Geo_{ℕ*}(p)^{*m}` (negative binomial, `m ≥ 1`,
`p ∈ (0,1]`) is independent of the iid `Exp(λ)` sequence `(X_n)`, then
`X_1+⋯+X_Y ∼ Exp(pλ)^{*m} = Gamma(m,pλ)`; (b) «cela correspond au phénomène observé dans
l'exemple `ppc`»: the compound Poisson process of intensity `λ` built on a Bernoulli
process of parameter `p` is a Poisson process of intensity `λp` (independent
`Poi(λp Δt)` increments and the counting characterization `PPS(0,λp)`). -/
theorem source_negative_binomial_gamma_thinning_link
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (rate : ℝ) (hr : 0 < rate)
    (hXlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hXind : iIndepFun X P)
    (G : Ω → ℕ) (hG : Measurable G) (p : unitInterval) (hp : p ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (hGlaw : HasLaw G (sourceNatConvPow ((geometricMeasure p).map Nat.succ) (m - 1)) P)
    (hGX : IndepFun G (fun ω i => X i ω) P)
    (Y : ℕ → Ω → ℕ) (hY : ∀ i, Measurable (Y i))
    (hYlaw : ∀ i, HasLaw (Y i) (Ber(1, 0, p)) P) (hYind : iIndepFun Y P)
    (N : Ω → ℝ → ℕ) (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hpps : PpsSourceCounting P N rate)
    (hZN : IndepFun (fun ω m => sourceThinPath Y m ω) N P) :
    (HasLaw (sourceGeometricSelectedSum X G)
        (positiveConvolutionPower (sourceExponentialProbabilityLaw ((p : ℝ) * rate)
          (mul_pos (lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))) hr)) (m - 1) :
          Measure ℝ) P ∧
      (positiveConvolutionPower (sourceExponentialProbabilityLaw ((p : ℝ) * rate)
          (mul_pos (lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))) hr)) (m - 1) :
          Measure ℝ) = gammaMeasure (m : ℝ) ((p : ℝ) * rate)) ∧
    PpsSourcePoissonIncrements P (sourceThinned Y N) ((p : ℝ) * rate) ∧
    PpsSourceCounting P (sourceThinned Y N) ((p : ℝ) * rate) := by
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne (unitInterval.nonneg p)
    (fun h => hp (Subtype.ext h.symm))
  have hT := source_bernoulli_compound_poisson_pps P Y hY p hYlaw hYind N hN rate hr hpps hZN
  exact ⟨source_negative_binomial_gamma_mixture P X hX rate hr hXlaw hXind G hG p hp m hm
    hGlaw hGX, hT.2.1, hT.2.2.1 hp0⟩

end ProSto.Poisson
