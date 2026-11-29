import ProSto.Poisson.SourceCtmcMinimalKernel
import ProSto.Poisson.SourceCtmcTransitionKernel
import ProSto.Poisson.ExponentialMemorylessnessForward

/-! Probabilistic identification for ch-poisson.tex lines 1880–1912 without any bound on the
rates: for the actual (non-explosive) construction, `ℙ(Z_0 = x, Z_n = y, T_n ≤ t < T_{n+1})`
equals `ν(x) P^{(n)}_t(x,y)` (via the conditional product law of the waits and the path
probabilities of the embedded chain, then Fubini on the first wait), and hence
`P_t(x,y) = ℙ(X_t = y | X_0 = x) = P̄_t(x,y)` at every state charged by the initial law. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace ProSto.Poisson

variable {E : Type*} [Countable E]

/-- Waits `w_0,…,w_n` such that `w_0+⋯+w_{n-1} ≤ t < w_0+⋯+w_n`. -/
def ctmcWaitBox (n : ℕ) (t : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {w | ∑ i : Fin n, w (Fin.castSucc i) ≤ t ∧ t < ∑ i, w i}

theorem measurableSet_ctmcWaitBox (n : ℕ) (t : ℝ) : MeasurableSet (ctmcWaitBox n t) := by
  have h1 : Measurable (fun w : Fin (n + 1) → ℝ => ∑ i : Fin n, w (Fin.castSucc i)) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply _
  have h2 : Measurable (fun w : Fin (n + 1) → ℝ => ∑ i, w i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply _
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const h2)

/-- Probability, under independent `Exp(λ(a_i))` waits, that exactly `n` jumps occurred by `t`. -/
def ctmcBoxProb (rate : E → ℝ) (n : ℕ) (a : Fin (n + 1) → E) (t : ℝ) : ℝ≥0∞ :=
  Measure.pi (fun i => expMeasure (rate (a i))) (ctmcWaitBox n t)

theorem expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

variable (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
include hr

theorem ctmcBoxProb_measurable (n : ℕ) (a : Fin (n + 1) → E) :
    Measurable (fun t => ctmcBoxProb rate n a t) := by
  haveI : ∀ i, IsProbabilityMeasure (expMeasure (rate (a i))) :=
    fun i => isProbabilityMeasure_expMeasure (hr _)
  have h1 : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => ∑ i : Fin n, p.2 (Fin.castSucc i)) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).comp measurable_snd
  have h2 : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => ∑ i, p.2 i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).comp measurable_snd
  have hS : MeasurableSet {p : ℝ × (Fin (n + 1) → ℝ) |
      ∑ i : Fin n, p.2 (Fin.castSucc i) ≤ p.1 ∧ p.1 < ∑ i, p.2 i} :=
    (measurableSet_le h1 measurable_fst).inter (measurableSet_lt measurable_fst h2)
  exact measurable_measure_prodMk_left hS

theorem ctmcBoxProb_neg (n : ℕ) (a : Fin (n + 1) → E) {t : ℝ} (ht : t < 0) :
    ctmcBoxProb rate n a t = 0 := by
  haveI : ∀ i, IsProbabilityMeasure (expMeasure (rate (a i))) :=
    fun i => isProbabilityMeasure_expMeasure (hr _)
  refine measure_mono_null (t := ⋃ i, Function.eval i ⁻¹' Iio 0) ?_
    (measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ (expMeasure_Iio_zero _))
  intro w hw
  by_contra hc
  simp only [mem_iUnion, mem_preimage, Function.eval, mem_Iio, not_exists, not_lt] at hc
  have : 0 ≤ ∑ i : Fin n, w (Fin.castSucc i) := Finset.sum_nonneg fun i _ => hc _
  exact absurd hw.1 (by linarith)

theorem ctmcBoxProb_zero (a : Fin 1 → E) {t : ℝ} (ht : 0 ≤ t) :
    ctmcBoxProb rate 0 a t = ENNReal.ofReal (Real.exp (-(rate (a 0) * t))) := by
  haveI : ∀ i, IsProbabilityMeasure (expMeasure (rate (a i))) :=
    fun i => isProbabilityMeasure_expMeasure (hr _)
  have hset : ctmcWaitBox 0 t = Set.pi univ (fun _ => Ioi t) := by
    ext w
    simp [ctmcWaitBox, ht]
  unfold ctmcBoxProb
  rw [hset, Measure.pi_pi, Fin.prod_univ_one]
  exact ExponentialMemorylessnessForward.expMeasure_tail (hr _) ht

theorem ctmcBoxProb_succ (n : ℕ) (a : Fin (n + 2) → E) (t : ℝ) :
    ctmcBoxProb rate (n + 1) a t = ∫⁻ s in Ioc 0 t,
      exponentialPDF (rate (a 0)) s * ctmcBoxProb rate n (Fin.tail a) (t - s) := by
  haveI : ∀ i, IsProbabilityMeasure (expMeasure (rate (a i))) :=
    fun i => isProbabilityMeasure_expMeasure (hr _)
  have hmp := measurePreserving_piFinSuccAbove (fun i => expMeasure (rate (a i))) 0
  set S : Set (ℝ × (Fin (n + 1) → ℝ)) := {p | p.2 ∈ ctmcWaitBox n (t - p.1)} with hSdef
  have hS : MeasurableSet S := by
    have h1 : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => ∑ i : Fin n, p.2 (Fin.castSucc i)) :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).comp measurable_snd
    have h2 : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => ∑ i, p.2 i) :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).comp measurable_snd
    exact (measurableSet_le h1 (measurable_const.sub measurable_fst)).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) h2)
  have hpre : ctmcWaitBox (n + 1) t = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 ⁻¹' S := by
    ext w
    simp only [ctmcWaitBox, hSdef, mem_preimage, mem_setOf_eq,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth,
      Fin.succAbove_zero]
    rw [Fin.sum_univ_succ (fun i => w (Fin.castSucc i)), Fin.sum_univ_succ (fun i => w i)]
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  unfold ctmcBoxProb
  rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  simp only [Fin.succAbove_zero]
  change ∫⁻ x, ctmcBoxProb rate n (Fin.tail a) (t - x)
      ∂(volume.withDensity (exponentialPDF (rate (a 0)))) = _
  have hg : Measurable fun x => ctmcBoxProb rate n (Fin.tail a) (t - x) :=
    (ctmcBoxProb_measurable rate hr n (Fin.tail a)).comp (measurable_const.sub measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF' _) hg]
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  simp only [Pi.mul_apply, indicator, mem_Ioc]
  change exponentialPDF (rate (a 0)) x * ctmcBoxProb rate n (Fin.tail a) (t - x) = _
  split_ifs with h
  · rfl
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [exponentialPDF_of_neg hneg, zero_mul]
    · have : t < x := by
        by_contra hc; exact h ⟨hpos, not_lt.mp hc⟩
      rw [ctmcBoxProb_neg rate hr n _ (by linarith), mul_zero]

omit hr in
/-- Weighted path sum: `∑_{a_0=x, a_n=y} K(a_0,a_1)⋯K(a_{n-1},a_n) ℙ(T_n ≤ t < T_{n+1} | a)`. -/
def ctmcPathSum (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E) (t : ℝ) : ℝ≥0∞ :=
  ∑' a : Fin (n + 1) → E, if a 0 = x ∧ a (Fin.last n) = y then
    (∏ i : Fin n, K (a (Fin.castSucc i)) (a i.succ)) * ctmcBoxProb rate n a t else 0

theorem ctmcPathSum_zero (K : E → E → ℝ≥0∞) (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    ctmcPathSum rate K 0 x y t = ctmcMinTerm rate K 0 t x y := by
  unfold ctmcPathSum
  rw [← (Equiv.funUnique (Fin 1) E).symm.tsum_eq]
  rw [tsum_eq_single x]
  · simp only [Equiv.funUnique_symm_apply, Fin.isValue, Fin.last_zero, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul, ctmcMinTerm_zero]
    by_cases hxy : x = y
    · subst hxy
      simp only [and_self, ite_true]
      rw [ctmcBoxProb_zero rate hr _ ht]
      simp
    · simp [hxy]
  · intro z hz
    simp [Equiv.funUnique_symm_apply, hz]

theorem ctmcPathSum_succ (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E) (t : ℝ) :
    ctmcPathSum rate K (n + 1) x y t = ∫⁻ s in Ioc 0 t,
      exponentialPDF (rate x) s * ∑' z, K x z * ctmcPathSum rate K n z y (t - s) := by
  unfold ctmcPathSum
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => E)).tsum_eq, ENNReal.tsum_prod']
  rw [tsum_eq_single x]
  swap
  · intro z hz
    refine ENNReal.tsum_eq_zero.mpr fun b => ?_
    simp [Fin.consEquiv, hz]
  have hm : ∀ b : Fin (n + 1) → E, Measurable (fun s => exponentialPDF (rate x) s *
      ctmcBoxProb rate n b (t - s)) := fun b => (measurable_exponentialPDF' _).mul
    ((ctmcBoxProb_measurable rate hr n b).comp (measurable_const.sub measurable_id))
  have hlhs : ∀ b : Fin (n + 1) → E,
      (if (Fin.consEquiv (fun _ : Fin (n + 2) => E) (x, b)) 0 = x ∧
          (Fin.consEquiv (fun _ : Fin (n + 2) => E) (x, b)) (Fin.last (n + 1)) = y then
        (∏ i : Fin (n + 1), K ((Fin.consEquiv (fun _ : Fin (n + 2) => E) (x, b)) (Fin.castSucc i))
          ((Fin.consEquiv (fun _ : Fin (n + 2) => E) (x, b)) i.succ)) *
          ctmcBoxProb rate (n + 1) (Fin.consEquiv (fun _ : Fin (n + 2) => E) (x, b)) t else 0) =
      ∫⁻ s in Ioc 0 t, (if b (Fin.last n) = y then K x (b 0) *
        (∏ i : Fin n, K (b (Fin.castSucc i)) (b i.succ)) *
          (exponentialPDF (rate x) s * ctmcBoxProb rate n b (t - s)) else 0) := by
    intro b
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, true_and]
    rw [← Fin.succ_last, Fin.cons_succ]
    split_ifs with hb
    · rw [ctmcBoxProb_succ rate hr, Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc,
        Fin.tail_cons]
      rw [← lintegral_const_mul _ (hm b)]
    · simp
  simp_rw [hlhs]
  rw [← lintegral_tsum (fun b => by
    split_ifs
    · exact ((hm b).const_mul _).aemeasurable
    · exact aemeasurable_const)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  -- pointwise algebra
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_eq_single (b 0)]
  · by_cases h1 : b (Fin.last n) = y
    · simp only [h1, and_self, ite_true]
      ring
    · simp [h1]
  · intro z hz
    have : ¬ (b 0 = z ∧ b (Fin.last n) = y) := fun h => hz h.1.symm
    simp [this]

/-- The path sums are the `n`-jump parts of the minimal kernel. -/
theorem ctmcPathSum_eq_minTerm (K : E → E → ℝ≥0∞) (n : ℕ) :
    ∀ t, 0 ≤ t → ∀ x y, ctmcPathSum rate K n x y t = ctmcMinTerm rate K n t x y := by
  induction n with
  | zero => intro t ht x y; exact ctmcPathSum_zero rate hr K x y ht
  | succ n ih =>
    intro t ht x y
    rw [ctmcPathSum_succ rate hr, ctmcMinTerm_succ]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp_rw [ih (t - s) (by linarith [hs.2])]

omit hr

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
open SourceCtmcOriginalConstruction

/-- The selected waits `W_k = E^{(Z_k)}_{k+1}` of the construction. -/
abbrev ctmcW (C : SourceCtmcOriginalConstruction Ω E) (ω : Ω) (k : ℕ) : ℝ :=
  sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω

theorem ctmc_box_iff (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (t : ℝ) (ω : Ω)
    (v : Fin (n + 1) → ℝ) (hv : ∀ i, v i = ctmcW C ω i) :
    v ∈ ctmcWaitBox n t ↔ sourcePoissonArrival (ctmcW C ω) n ≤ t ∧
      t < sourcePoissonArrival (ctmcW C ω) (n + 1) := by
  unfold ctmcWaitBox sourcePoissonArrival
  simp only [mem_setOf_eq, hv, Fin.coe_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun k => ctmcW C ω k) n,
    Fin.sum_univ_eq_sum_range (fun k => ctmcW C ω k) (n + 1)]

/-- `ℙ(Z_0 = x, Z_n = y, T_n ≤ t < T_{n+1}) = ν(x) P^{(n)}_t(x,y)` (no rate bound). -/
theorem ctmc_bracket_prob (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x y : E) :
    C.chain.measure {ω | C.chain.trajectory ω 0 = x ∧ C.chain.trajectory ω n = y ∧
      sourcePoissonArrival (ctmcW C ω) n ≤ t ∧ t < sourcePoissonArrival (ctmcW C ω) (n + 1)} =
      C.chain.initialLaw x * ctmcMinTerm C.rate C.chain.transition n t x y := by
  letI := C.chain.probability
  set μ := C.chain.measure
  set Z : ℕ → Ω → E := fun k ω => C.chain.trajectory ω k with hZdef
  have hZ : ∀ k, Measurable (Z k) := ProSto.Markov.sourceMarkovProcess_coordinate_measurable C.chain
  let D : (Fin (n + 1) → E) → Set Ω := fun a =>
    {ω | (a 0 = x ∧ a (Fin.last n) = y) ∧ (∀ i : Fin (n + 1), C.chain.trajectory ω i.val = a i) ∧
      sourceCtmcFixedWaitVector C.waits a ω ∈ ctmcWaitBox n t}
  have hfix : ∀ a ω, (∀ i : Fin (n + 1), C.chain.trajectory ω i.val = a i) →
      ∀ i, sourceCtmcFixedWaitVector C.waits a ω i = ctmcW C ω i := by
    intro a ω h i
    simp only [sourceCtmcFixedWaitVector, ctmcW, sourceCtmcWait, h i]
  have hEq : {ω | C.chain.trajectory ω 0 = x ∧ C.chain.trajectory ω n = y ∧
      sourcePoissonArrival (ctmcW C ω) n ≤ t ∧ t < sourcePoissonArrival (ctmcW C ω) (n + 1)} =
      ⋃ a, D a := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, D]
    constructor
    · rintro ⟨h0, hn, hb⟩
      refine ⟨fun i => C.chain.trajectory ω i.val, ⟨h0, by simpa using hn⟩, fun i => rfl, ?_⟩
      exact (ctmc_box_iff C n t ω _ (hfix _ ω fun i => rfl)).mpr hb
    · rintro ⟨a, ⟨h0, hn⟩, ha, hb⟩
      refine ⟨by rw [← h0]; exact ha 0, by rw [← hn]; simpa using ha (Fin.last n), ?_⟩
      exact (ctmc_box_iff C n t ω _ (hfix a ω ha)).mp hb
  have hfixm : ∀ a : Fin (n + 1) → E, Measurable (sourceCtmcFixedWaitVector C.waits a) :=
    fun a => measurable_pi_iff.mpr fun i => C.measurable_waits _
  have hhist : Measurable (sourceCtmcHistory (m := n + 1) Z) :=
    measurable_pi_iff.mpr (fun i => hZ i.val)
  have hHeq : ∀ a : Fin (n + 1) → E, {ω | ∀ i : Fin (n + 1), C.chain.trajectory ω i.val = a i} =
      sourceCtmcHistory (m := n + 1) Z ⁻¹' {a} := by
    intro a; ext ω; simp [sourceCtmcHistory, funext_iff, Z]
  have hDm : ∀ a, MeasurableSet (D a) := by
    intro a
    have : D a = {_ω | a 0 = x ∧ a (Fin.last n) = y} ∩
        ({ω | ∀ i : Fin (n + 1), C.chain.trajectory ω i.val = a i} ∩
          sourceCtmcFixedWaitVector C.waits a ⁻¹' ctmcWaitBox n t) := by
      ext ω; simp [D]
    rw [this, hHeq]
    exact (MeasurableSet.const _).inter ((hhist (measurableSet_singleton a)).inter
      (hfixm a (measurableSet_ctmcWaitBox n t)))
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    funext i
    exact (ha.2.1 i).symm.trans (hb.2.1 i)
  have hDμ : ∀ a, μ (D a) = if a 0 = x ∧ a (Fin.last n) = y then
      C.chain.initialLaw x * ((∏ i : Fin n, C.chain.transition (a (Fin.castSucc i)) (a i.succ)) *
        ctmcBoxProb C.rate n a t) else 0 := by
    intro a
    split_ifs with hc
    · have : D a = sourceCtmcHistory (m := n + 1) Z ⁻¹' {a} ∩
          sourceCtmcFixedWaitVector C.waits a ⁻¹' ctmcWaitBox n t := by
        rw [← hHeq]; ext ω; simp [D, hc]
      rw [this, (sourceCtmc_history_fixed_wait_independent μ Z hZ C.waits
        C.independent_chain_waits a).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a)
        (measurableSet_ctmcWaitBox n t), ← hHeq,
        ProSto.Markov.sourceMarkovProcess_prefix_probability C.chain n a, hc.1,
        ← Measure.map_apply (hfixm a) (measurableSet_ctmcWaitBox n t),
        (sourceCtmc_fixed_history_wait_law μ C.waits C.rate C.wait_law C.independent_waits a).map_eq,
        mul_assoc]
      rfl
    · have : D a = ∅ := by ext ω; simp [D, hc]
      rw [this, measure_empty]
  rw [hEq, measure_iUnion hdisj hDm]
  simp_rw [hDμ]
  rw [← ctmcPathSum_eq_minTerm C.rate C.rate_pos C.chain.transition n t ht x y, ctmcPathSum,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  split_ifs <;> simp

/-- Identification (no rate bound, non-explosion as in the source): for every state `x`
charged by the initial law, `P_t(x,y) = ℙ(X_t = y | X_0 = x) = P̄_t(x,y)`. -/
theorem ctmc_transitionKernel_eq_minKernel (C : SourceCtmcOriginalConstruction Ω E) (t : ℝ≥0)
    (x y : E) (hx : C.chain.initialLaw x ≠ 0) :
    C.transitionKernel t x y = ctmcMinKernel C.rate C.chain.transition t x y := by
  letI := C.chain.probability
  set μ := C.chain.measure
  have hgood : ∀ᵐ ω ∂μ, (∀ k, 0 < ctmcW C ω k) ∧
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.chain.trajectory ω k) C.waits) ω = ∞ :=
    (sourceCtmc_waits_positive_ae μ _ C.waits C.rate C.rate_pos C.wait_law).and C.nonexplosion
  have hpm : ∀ (s : ℝ≥0) (z : E), MeasurableSet {ω | C.path ω s = z} :=
    fun s z => (measurableSet_singleton z).preimage (C.path_measurable s)
  have hZ0m : MeasurableSet {ω | C.chain.trajectory ω 0 = x} :=
    (measurableSet_singleton x).preimage
      (ProSto.Markov.sourceMarkovProcess_coordinate_measurable C.chain 0)
  -- the events `F n = {Z_0 = x, Z_n = y, N_t = n}`
  let F : ℕ → Set Ω := fun n => {ω | C.chain.trajectory ω 0 = x ∧ C.chain.trajectory ω n = y ∧
    sourcePoissonCount (ctmcW C ω) t = n}
  have hFm : ∀ n, MeasurableSet (F n) := by
    intro n
    have hN : Measurable (fun ω => sourcePoissonCount (ctmcW C ω) t) :=
      (measurable_sourcePoissonCount _).comp (measurable_pi_iff.mpr fun k =>
        sourceCtmcWait_measurable _
          (ProSto.Markov.sourceMarkovProcess_coordinate_measurable C.chain) _ C.measurable_waits k)
    exact hZ0m.inter (((measurableSet_singleton y).preimage
      (ProSto.Markov.sourceMarkovProcess_coordinate_measurable C.chain n)).inter
      ((measurableSet_singleton n).preimage hN))
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    intro a b hab
    exact Set.disjoint_left.2 fun ω ha hb => hab (ha.2.2.symm.trans hb.2.2)
  have hU : {ω | C.chain.trajectory ω 0 = x} ∩ {ω | C.path ω t = y} = ⋃ n, F n := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, F]
    constructor
    · rintro ⟨h0, ht⟩; exact ⟨_, h0, ht, rfl⟩
    · rintro ⟨n, h0, hn, hc⟩
      refine ⟨h0, ?_⟩
      change C.chain.trajectory ω (sourcePoissonCount (ctmcW C ω) t) = y
      rw [hc]; exact hn
  have hFn : ∀ n, μ (F n) = C.chain.initialLaw x *
      ctmcMinTerm C.rate C.chain.transition n t x y := by
    intro n
    refine (measure_congr ?_).trans (ctmc_bracket_prob C n t.2 x y)
    rw [Filter.eventuallyEq_set]
    filter_upwards [hgood] with ω ⟨hp, hne⟩
    have hb := sourcePoissonCount_eq_iff_bracket (ctmcW C ω) t t.2 hp
      (sourceCtmc_arrivals_unbounded _ C.waits ω hp hne) n
    simp only [F, mem_setOf_eq]
    rw [hb]
    exact Iff.rfl
  have hjoint : μ ({ω | C.path ω 0 = x} ∩ {ω | C.path ω t = y}) =
      C.chain.initialLaw x * ctmcMinKernel C.rate C.chain.transition t x y := by
    have hae : ({ω | C.path ω 0 = x} ∩ {ω | C.path ω t = y} : Set Ω) =ᵐ[μ]
        ({ω | C.chain.trajectory ω 0 = x} ∩ {ω | C.path ω t = y} : Set Ω) := by
      filter_upwards [C.path_zero_ae] with ω hω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hω]
    rw [measure_congr hae, hU, measure_iUnion hFd hFm]
    simp_rw [hFn]
    rw [ENNReal.tsum_mul_left]
    rfl
  have hfin : C.chain.initialLaw x ≠ ∞ := by
    rw [← C.chain.initial_atom x]; exact measure_ne_top _ _
  have h2 := C.joint_eq t x y
  rw [hjoint] at h2
  exact ((ENNReal.mul_right_inj hx hfin).mp h2).symm

end Probability

end ProSto.Poisson
