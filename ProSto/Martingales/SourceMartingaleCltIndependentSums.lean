import ProSto.Martingales.SourceMartingaleCltLindebergRemarks
import ProSto.Martingales.SourceIndependentSumMartingale
import ProSto.Martingales.SimpleWalkIncrementFiltration
import ProSto.Martingales.SimpleWalkNaturalFiltration
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi

/-! ch-martingales.tex lines 2776–2785: Theorem `tlcmart` applied to
`M_n = Z_1 + ⋯ + Z_n` with independent, centred, square-integrable, not
necessarily identically distributed `Z_n`. Then `⟨M⟩_n = s_1² + ⋯ + s_n²`
(deterministic) with `s_i² = E(Z_i²)`; if `s_i² = 1/i`, `⟨M⟩_n ∼ log n`, and the
CLT gives fluctuations of order `√(log n)` instead of `√n` (a concrete
bounded example is constructed, so the hypotheses are satisfiable).

Lean indexing: `Z k` is the source `Z_{k+1}`; `simpleWalkPath Z n = Σ_{k<n} Z k`
is the source `M_n`; the filtration is `σ(Z_0, …, Z_{n-1})`, which equals the
natural filtration of `M` (`simpleWalk_naturalFiltration_eq_incrementFiltration`). -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Lines 2776–2783: for independent centred square-integrable `Z_k`, the partial
sums form a square-integrable martingale for their natural filtration and
`⟨M⟩_n = Σ_{k≤n} E(Z_k²)` almost surely. -/
theorem source_independent_sum_bracket (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (h2 : ∀ n, MemLp (Z n) 2 P) (hmean : ∀ n, ∫ ω, Z n ω ∂P = 0) :
    Filtration.natural (simpleWalkPath Z)
        (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable) =
      simpleWalkIncrementFiltration Z hm ∧
    Martingale (simpleWalkPath Z) (simpleWalkIncrementFiltration Z hm) P ∧
    (∀ n, MemLp (simpleWalkPath Z n) 2 P) ∧
    ∀ n, obliqueBracket (simpleWalkIncrementFiltration Z hm) P (simpleWalkPath Z) n =ᵐ[P]
      fun _ => ∑ k ∈ Finset.range n, ∫ ω, Z k ω ^ 2 ∂P := by
  have hI : ∀ n, Integrable (Z n) P := fun n => (h2 n).integrable one_le_two
  have hnat := simpleWalk_naturalFiltration_eq_incrementFiltration Z hm
  obtain ⟨-, -, -, -, -, -, hmart, -⟩ := source_independent_sum_martingale P Z hm hi hI 0 0 hmean
  have hshift := source_natural_deterministic_shift (simpleWalkPath Z)
    (simpleWalkPath_measurable Z hm) (fun _ => 0)
  have hMM : Martingale (simpleWalkPath Z) (simpleWalkIncrementFiltration Z hm) P := by
    have hf : (fun n ω => simpleWalkPath Z n ω + 0 - (n : ℝ) * 0) = simpleWalkPath Z := by
      funext n ω; simp
    have hFF : Filtration.natural (fun n ω => simpleWalkPath Z n ω + 0)
        (fun n => ((simpleWalkPath_measurable Z hm n).add measurable_const).stronglyMeasurable) =
        simpleWalkIncrementFiltration Z hm := hshift.trans hnat
    rw [hf, hFF] at hmart
    exact hmart
  have hL2 : ∀ n, MemLp (simpleWalkPath Z n) 2 P := fun n => memLp_finsetSum _ fun k _ => h2 k
  refine ⟨hnat, hMM, hL2, fun n => ?_⟩
  have hk : ∀ k, obliqueBracketIncrement (simpleWalkIncrementFiltration Z hm) P (simpleWalkPath Z) k
      =ᵐ[P] fun _ => ∫ ω, Z k ω ^ 2 ∂P := by
    intro k
    have hinc : (fun ω => (simpleWalkPath Z (k+1) ω - simpleWalkPath Z k ω) ^ 2) =
        fun ω => Z k ω ^ 2 := by
      funext ω; simp [simpleWalkPath, Finset.sum_range_succ]
    have hind := simpleWalkIncrement_independent_past P Z hm hi k
    have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
    rw [hb] at hind
    have hZk : Measurable[MeasurableSpace.comap (Z k) inferInstance] (Z k) := comap_measurable _
    unfold obliqueBracketIncrement
    rw [hinc]
    exact condExp_indep_eq (hm k).comap_le ((simpleWalkIncrementFiltration Z hm).le k)
      (hZk.pow_const 2).stronglyMeasurable hind
  have hall := ae_all_iff.mpr hk
  filter_upwards [hall] with ω hω
  simp only [obliqueBracket, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hω k

/-- Lines 2776–2778: Theorem `tlcmart` applies to `M_n = Z_1+⋯+Z_n` with independent,
centred, square-integrable (not necessarily identically distributed) `Z_n`: the
conditional quantities in (i) and (ii) are a.s. the deterministic ones, so for
`0 < σ_n → ∞` with `(s_1²+⋯+s_n²)/σ_n² → 1` and the classical Lindeberg condition
`σ_n⁻² Σ_{k≤n} E(Z_k² 1{|Z_k| > εσ_n}) → 0`, one gets `M_n/σ_n → N(0,1)`. -/
theorem source_independent_sum_clt (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (h2 : ∀ n, MemLp (Z n) 2 P) (hmean : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n) (hσ : Tendsto σ atTop atTop)
    (hV : Tendsto (fun n => (∑ k ∈ Finset.range n, ∫ ω, Z k ω ^ 2 ∂P) / (σ n)^2) atTop (𝓝 1))
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (∑ k ∈ Finset.range n,
      ∫ ω, martingaleCltTailSquare (ε * σ n) (Z k ω) ∂P) / (σ n)^2) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => simpleWalkPath Z n ω / σ n) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  obtain ⟨-, hM, hL2, hB⟩ := source_independent_sum_bracket P Z hm hi h2 hmean
  -- a deterministic sequence converging to `c` converges in probability
  have hdet : ∀ (u : ℕ → Ω → ℝ) (v : ℕ → ℝ) (c : ℝ), Tendsto v atTop (𝓝 c) →
      (∀ n, u n =ᵐ[P] fun _ => v n) → TendstoInMeasure P u atTop (fun _ => c) := by
    intro u v c hv hu
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [(Metric.tendsto_nhds.mp hv) ε hε] with n hn
    apply measure_mono_null (t := {ω | u n ω ≠ v n})
    · intro ω hω heq
      simp only [Set.mem_setOf_eq, not_not] at hω heq
      rw [heq] at hω; linarith
    · rw [← ae_iff]; filter_upwards [hu n] with ω hω; simpa using hω
  apply tlcmart_full_source_theorem P (simpleWalkIncrementFiltration Z hm) (simpleWalkPath Z)
    hM hL2 σ hs hσ
  · refine hdet _ _ 1 hV fun n => ?_
    filter_upwards [hB n] with ω hω
    simp only [hω]
  · intro δ hδ
    refine hdet _ _ 0 (hLind δ hδ) fun n => ?_
    have hk : ∀ k, P[(fun z => martingaleCltTailSquare (δ * σ n)
        (simpleWalkPath Z (k+1) z - simpleWalkPath Z k z)) | simpleWalkIncrementFiltration Z hm k]
        =ᵐ[P] fun _ => ∫ ω, martingaleCltTailSquare (δ * σ n) (Z k ω) ∂P := by
      intro k
      have hinc : (fun z => martingaleCltTailSquare (δ * σ n)
          (simpleWalkPath Z (k+1) z - simpleWalkPath Z k z)) =
          fun z => martingaleCltTailSquare (δ * σ n) (Z k z) := by
        funext z; simp [simpleWalkPath, Finset.sum_range_succ]
      have hind := simpleWalkIncrement_independent_past P Z hm hi k
      have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
      rw [hb] at hind
      have hZk : Measurable[MeasurableSpace.comap (Z k) inferInstance] (Z k) := comap_measurable _
      have hT : Measurable (fun x : ℝ => martingaleCltTailSquare (δ * σ n) x) := by
        unfold martingaleCltTailSquare
        exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
          (measurable_id.pow_const 2) measurable_const
      rw [hinc]
      exact condExp_indep_eq (hm k).comap_le ((simpleWalkIncrementFiltration Z hm).le k)
        (hT.comp hZk).stronglyMeasurable hind
    filter_upwards [ae_all_iff.mpr hk] with ω hω
    simp only [martingaleCltOriginalLindeberg]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hω k

/-- The real harmonic number `Σ_{i=1}^n 1/i`. -/
theorem source_harmonic_eq (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1) := by
  simp [harmonic]

/-- Lines 2783–2784: if `s_i² = 1/i`, then `s_1² + ⋯ + s_n² ∼ log n`. -/
theorem source_harmonic_equiv_log :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1)) / Real.log n) atTop (𝓝 1) := by
  have hup : Tendsto (fun n : ℕ => 1 + 1 / Real.log n) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [le_div_iff₀ hlog, one_mul, ← source_harmonic_eq]
    refine le_trans ?_ (log_add_one_le_harmonic n)
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [div_le_iff₀ hlog, add_mul, one_div, inv_mul_cancel₀ hlog.ne', ← source_harmonic_eq]
    linarith [harmonic_le_one_add_log n]

theorem source_harmonic_ge_one (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, ne_eq, one_ne_zero, not_false_eq_true, div_self]
  have : 0 ≤ ∑ k ∈ Finset.range m, 1 / (((k+1:ℕ):ℝ) + 1) :=
    Finset.sum_nonneg fun k _ => by positivity
  linarith

/-- Lines 2776–2785 (refined target `nonIID-logarithmic-variance-CLT`): for
independent centred `Z_i` with `E(Z_i²) = 1/i` and uniformly bounded `|Z_i| ≤ C`,
Theorem `tlcmart` applies with `σ_n² = s_1²+⋯+s_n²` (for `n ≥ 1`) and gives
`M_n/√(log n) → N(0,1)` in law: fluctuations of order `√(log n)`, not `√n`. -/
theorem source_log_variance_clt (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (h2 : ∀ n, MemLp (Z n) 2 P) (hmean : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (hvar : ∀ k, ∫ ω, Z k ω ^ 2 ∂P = 1 / ((k:ℝ) + 1))
    (C : ℝ) (hC : ∀ k, ∀ᵐ ω ∂P, |Z k ω| ≤ C) :
    TendstoInDistribution (fun n ω => simpleWalkPath Z n ω /
        Real.sqrt (max (∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1)) 1)) atTop id (fun _ => P)
      (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω => simpleWalkPath Z n ω / Real.sqrt (Real.log n)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  obtain ⟨-, hM, hL2, hB⟩ := source_independent_sum_bracket P Z hm hi h2 hmean
  set H : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1) with hH
  set σ : ℕ → ℝ := fun n => Real.sqrt (max (H n) 1) with hσdef
  have hs : ∀ n, 0 < σ n := fun n => Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hHtop : Tendsto H atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    show Real.log (((n+1:ℕ):ℝ)) ≤ H n
    calc Real.log (((n+1:ℕ):ℝ)) ≤ ((harmonic n : ℚ) : ℝ) := log_add_one_le_harmonic n
      _ = H n := by rw [source_harmonic_eq]
  have hσtop : Tendsto σ atTop atTop := by
    refine (Real.tendsto_sqrt_atTop).comp ?_
    exact tendsto_atTop_mono (fun n => le_max_left _ _) hHtop
  have hV : TendstoInMeasure P (fun n ω => obliqueBracket (simpleWalkIncrementFiltration Z hm) P
      (simpleWalkPath Z) n ω / (σ n)^2) atTop (fun _ => 1) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply measure_mono_null (t := {ω | obliqueBracket (simpleWalkIncrementFiltration Z hm) P
      (simpleWalkPath Z) n ω ≠ H n})
    · intro ω hω heq
      simp only [Set.mem_setOf_eq] at hω
      have hH1 := source_harmonic_ge_one n hn
      have hsq : (σ n)^2 = H n := by
        simp only [hσdef]
        rw [Real.sq_sqrt (by positivity), max_eq_left hH1]
      have heq' : obliqueBracket (simpleWalkIncrementFiltration Z hm) P (simpleWalkPath Z) n ω = H n := by
        simpa using heq
      rw [heq', hsq, div_self (by linarith), dist_self] at hω
      linarith
    · rw [← ae_iff]
      filter_upwards [hB n] with ω hω
      simp only [hω, hH]
      exact Finset.sum_congr rfl fun k _ => hvar k
  have hL := fun δ (hδ : 0 < δ) => (source_bounded_increments_lindeberg P
    (simpleWalkIncrementFiltration Z hm) (simpleWalkPath Z) σ hσtop C
    (fun k => by simpa [simpleWalkPath, Finset.sum_range_succ] using hC k) δ hδ).2
  have hclt := tlcmart_full_source_theorem P (simpleWalkIncrementFiltration Z hm) (simpleWalkPath Z)
    hM hL2 σ hs hσtop hV hL
  refine ⟨hclt, ?_⟩
  -- deterministic correction `σ_n/√(log n) → 1`
  let c : ℕ → ℝ := fun n => σ n / Real.sqrt (Real.log n)
  have hc : Tendsto c atTop (𝓝 1) := by
    have hr : Tendsto (fun n : ℕ => max (H n) 1 / Real.log n) atTop (𝓝 1) := by
      apply source_harmonic_equiv_log.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [max_eq_left (source_harmonic_ge_one n hn)]
    have h := (Real.continuous_sqrt.tendsto 1).comp hr
    rw [Real.sqrt_one] at h
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply, c, hσdef]
    rw [Real.sqrt_div' _ (Real.log_natCast_nonneg n)]
  have hcm : TendstoInMeasure P (fun n (_ : Ω) => c n) atTop (fun _ => 1) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [(Metric.tendsto_nhds.mp hc) ε hε] with n hn
    have : {ω : Ω | ε ≤ dist (c n) 1} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hn
    rw [this, measure_empty]
  have h := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hcm (fun n => aemeasurable_const)
  have e1 : (fun n ω => (fun p : ℝ × ℝ => p.1 * p.2) (simpleWalkPath Z n ω / σ n, c n)) =
      fun n ω => simpleWalkPath Z n ω / Real.sqrt (Real.log n) := by
    funext n ω
    simp only [c]
    have := (hs n).ne'
    field_simp
  have e2 : (fun ω : ℝ => (fun p : ℝ × ℝ => p.1 * p.2) (id ω, (1:ℝ))) = id := by
    funext ω; simp
  rw [e1, e2] at h
  exact h

/-- Two-point law `(δ_a + δ_{-a})/2`. -/
def sourceSymmetricTwoPoint (a : ℝ) : Measure ℝ :=
  (1/2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac (-a))

instance (a : ℝ) : IsProbabilityMeasure (sourceSymmetricTwoPoint a) := by
  constructor
  simp only [sourceSymmetricTwoPoint, Measure.smul_apply, Measure.add_apply, measure_univ,
    smul_eq_mul]
  rw [← two_mul, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem sourceSymmetricTwoPoint_integral (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂sourceSymmetricTwoPoint a = (f a + f (-a)) / 2 := by
  rw [sourceSymmetricTwoPoint, integral_smul_measure, integral_add_measure
    (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem sourceSymmetricTwoPoint_ae (a : ℝ) :
    ∀ᵐ x ∂sourceSymmetricTwoPoint a, x = a ∨ x = -a := by
  rw [ae_iff, sourceSymmetricTwoPoint, Measure.smul_apply, Measure.add_apply]
  have h1 : Measure.dirac a {x : ℝ | ¬(x = a ∨ x = -a)} = 0 := by
    rw [Measure.dirac_apply' _ (by measurability)]; simp
  have h2 : Measure.dirac (-a) {x : ℝ | ¬(x = a ∨ x = -a)} = 0 := by
    rw [Measure.dirac_apply' _ (by measurability)]; simp
  simp [h1, h2]

/-- Lines 2783–2785, satisfiability: on `ℝ^ℕ` with the product of the laws
`(δ_{1/√i} + δ_{-1/√i})/2`, the coordinates are independent, centred, bounded by
`1`, with `E(Z_i²) = 1/i`; hence `M_n/√(log n) → N(0,1)` in law. -/
theorem source_log_variance_clt_example :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun k => sourceSymmetricTwoPoint (1 / Real.sqrt ((k:ℝ) + 1)))
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ω k
    iIndepFun Z P ∧ (∀ k, ∫ ω, Z k ω ∂P = 0) ∧ (∀ k, ∫ ω, Z k ω ^ 2 ∂P = 1 / ((k:ℝ) + 1)) ∧
    (∀ k, ∀ᵐ ω ∂P, |Z k ω| ≤ 1) ∧
    TendstoInDistribution (fun n ω => simpleWalkPath Z n ω / Real.sqrt (Real.log n)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  intro P Z
  have hm : ∀ k, Measurable (Z k) := fun k => measurable_pi_apply k
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hlaw (k : ℕ) : P.map (Z k) = sourceSymmetricTwoPoint (1 / Real.sqrt ((k:ℝ) + 1)) :=
    Measure.infinitePi_map_eval _ k
  have hint (k : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
      ∫ ω, f (Z k ω) ∂P = (f (1 / Real.sqrt ((k:ℝ) + 1)) + f (-(1 / Real.sqrt ((k:ℝ) + 1)))) / 2 := by
    rw [← integral_map (hm k).aemeasurable hf.aestronglyMeasurable, hlaw,
      sourceSymmetricTwoPoint_integral]
  have hmean (k : ℕ) : ∫ ω, Z k ω ∂P = 0 := by
    have := hint k id measurable_id; simp only [id] at this; rw [this]; ring
  have hvar (k : ℕ) : ∫ ω, Z k ω ^ 2 ∂P = 1 / ((k:ℝ) + 1) := by
    rw [hint k (fun x => x^2) (measurable_id.pow_const 2)]
    have hpos : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
    simp only [neg_sq, div_pow, one_pow, Real.sq_sqrt hpos]
    ring
  have hbd (k : ℕ) : ∀ᵐ ω ∂P, |Z k ω| ≤ 1 := by
    have h := sourceSymmetricTwoPoint_ae (1 / Real.sqrt ((k:ℝ) + 1))
    rw [← hlaw k] at h
    have h' := ae_of_ae_map (hm k).aemeasurable h
    filter_upwards [h'] with ω hω
    have hle : 1 / Real.sqrt ((k:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have hnn : 0 ≤ 1 / Real.sqrt ((k:ℝ) + 1) := by positivity
    rcases hω with h1 | h1
    · rw [h1, abs_of_nonneg hnn]; exact hle
    · rw [h1, abs_neg, abs_of_nonneg hnn]; exact hle
  have h2 (k : ℕ) : MemLp (Z k) 2 P := by
    refine MemLp.of_bound (hm k).aestronglyMeasurable 1 ?_
    filter_upwards [hbd k] with ω hω
    simpa [Real.norm_eq_abs] using hω
  exact ⟨hi, hmean, hvar, hbd,
    (source_log_variance_clt P Z hm hi h2 hmean hvar 1 hbd).2⟩

end ProSto.Martingales
