import ProSto.Martingales.SourceMartingaleCltIndependentSums

/-!
# Lines 2741–2758: what the conditional Lindeberg condition excludes, and what it does not

Source (ch-martingales.tex:2748–2752): "La condition exclut notamment qu'un accroissement
porte une part non négligeable de la variance totale, une telle contribution pouvant
empêcher l'émergence d'une gaussienne par moyennisation (phénomène central limite), même si
l'échec de Lindeberg n'exclut pas à lui seul une limite gaussienne."

Three assertions are formalized (Lean `k = 0..n-1` is source `k = 1..n`; `Δ_{k+1} = M_{k+1} - M_k`;
`⟨M⟩_n = Σ_{k<n} E(Δ_{k+1}² | ℱ_k)`):

1. `source_lindeberg_excludes_dominant_increment`: under (ii), no increment carries a
   non-negligible share of the variance:
   `P(∃ k < n, E(Δ_{k+1}² | ℱ_k) > η σ_n²) → 0` for every `η > 0`.
2. `source_dominant_increment_prevents_gaussian`: such a contribution can prevent the
   Gaussian limit: for independent `Z_k = ±2^k` (fair signs) and `σ_n = 2^n/√3`,
   condition (i) holds, the last increment carries the share `3/4` of the variance,
   condition (ii) fails, and `M_n/σ_n` does not converge in law to `N(0,1)`
   (indeed `|M_n/σ_n| < √3` a.s.).
3. `source_lindeberg_failure_gaussian_limit`: failure of (ii) alone does not exclude a
   Gaussian limit: for independent `Z_k ∼ N(0, 4^k)` and `σ_n² = (4^n - 1)/3` (`n ≥ 1`),
   (i) holds, (ii) fails, and yet `M_n/σ_n ∼ N(0,1)` exactly for `n ≥ 1`, so
   `M_n/σ_n → N(0,1)` in law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

theorem martingaleCltTailSquare_measurable (a : ℝ) :
    Measurable (fun x : ℝ => martingaleCltTailSquare a x) := by
  unfold martingaleCltTailSquare
  exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    (measurable_id.pow_const 2) measurable_const

theorem sq_le_sq_add_tailSquare {a : ℝ} (_ha : 0 ≤ a) (x : ℝ) :
    x ^ 2 ≤ a ^ 2 + martingaleCltTailSquare a x := by
  unfold martingaleCltTailSquare
  split_ifs with h
  · nlinarith [sq_nonneg a]
  · have h' : |x| ≤ a := not_lt.mp h
    have := sq_le_sq' (neg_le_of_abs_le h') (le_of_abs_le h')
    linarith

/-! ### 1. Lindeberg excludes a dominant increment -/

/-- Lines 2748–2749: under the conditional Lindeberg condition (ii), no single increment
carries a non-negligible share of the total variance `σ_n²`:
`P(∃ k < n, E(Δ_{k+1}² | ℱ_k) > η σ_n²) → 0` for every `η > 0`. -/
theorem source_lindeberg_excludes_dominant_increment (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 P)
    (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hL : ∀ δ : ℝ, 0 < δ →
      TendstoInMeasure P (martingaleCltOriginalLindeberg P ℱ M σ δ) atTop (0 : Ω → ℝ))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => P {ω | ∃ k < n, η * (σ n) ^ 2 < obliqueBracketIncrement ℱ P M k ω})
      atTop (𝓝 0) := by
  set δ := Real.sqrt (η / 2) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδsq : δ ^ 2 = η / 2 := Real.sq_sqrt (by positivity)
  have hLd := (tendstoInMeasure_iff_dist.mp (hL δ hδ)) (η / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLd (fun _ => zero_le)
    (fun n => ?_)
  apply measure_mono_ae
  have hσn := hs n
  set a := δ * σ n with ha
  have ha0 : 0 ≤ a := by positivity
  have hdiff (k : ℕ) : MemLp (fun z => M (k + 1) z - M k z) 2 P := (hL2 (k + 1)).sub (hL2 k)
  have hTint (k : ℕ) : Integrable (fun z => martingaleCltTailSquare a (M (k + 1) z - M k z)) P := by
    refine (hdiff k).integrable_sq.mono'
      ((martingaleCltTailSquare_measurable a).comp_aemeasurable
        (hdiff k).aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (martingaleCltTailSquare_nonneg _ _)]
    exact martingaleCltTailSquare_le _ _
  have hup (k : ℕ) : obliqueBracketIncrement ℱ P M k ≤ᵐ[P]
      fun ω => a ^ 2 + P[(fun z => martingaleCltTailSquare a (M (k + 1) z - M k z)) | ℱ k] ω := by
    have hmono := condExp_mono (m := ℱ k) (hdiff k).integrable_sq
      ((integrable_const (a ^ 2)).add (hTint k))
      (Eventually.of_forall fun z => sq_le_sq_add_tailSquare ha0 (M (k + 1) z - M k z))
    have hadd := condExp_add (integrable_const (a ^ 2)) (hTint k) (ℱ k) (μ := P)
    unfold obliqueBracketIncrement
    filter_upwards [hmono, hadd] with ω h1 h2
    refine h1.trans (le_of_eq ?_)
    rw [h2, Pi.add_apply, condExp_const (ℱ.le k)]
  have hnn (k : ℕ) : 0 ≤ᵐ[P] P[(fun z => martingaleCltTailSquare a (M (k + 1) z - M k z)) | ℱ k] :=
    condExp_nonneg (Eventually.of_forall fun z => martingaleCltTailSquare_nonneg _ _)
  filter_upwards [ae_all_iff.mpr hup, ae_all_iff.mpr hnn] with ω hu hp
  rintro ⟨k, hk, hbig⟩
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
  have hsum : P[(fun z => martingaleCltTailSquare a (M (k + 1) z - M k z)) | ℱ k] ω ≤
      ∑ j ∈ Finset.range n,
        P[(fun z => martingaleCltTailSquare a (M (j + 1) z - M j z)) | ℱ j] ω :=
    Finset.single_le_sum (f := fun j =>
      P[(fun z => martingaleCltTailSquare a (M (j + 1) z - M j z)) | ℱ j] ω)
      (fun j _ => hp j) (Finset.mem_range.mpr hk)
  have hLe : martingaleCltOriginalLindeberg P ℱ M σ δ n ω =
      (∑ j ∈ Finset.range n,
        P[(fun z => martingaleCltTailSquare a (M (j + 1) z - M j z)) | ℱ j] ω) / (σ n) ^ 2 := rfl
  have hσ2 : 0 < (σ n) ^ 2 := by positivity
  have ha2 : a ^ 2 = η / 2 * (σ n) ^ 2 := by rw [ha, mul_pow, hδsq]
  have hgt : η / 2 * (σ n) ^ 2 < ∑ j ∈ Finset.range n,
      P[(fun z => martingaleCltTailSquare a (M (j + 1) z - M j z)) | ℱ j] ω := by
    have := hu k; linarith
  have : η / 2 < martingaleCltOriginalLindeberg P ℱ M σ δ n ω := by
    rw [hLe, lt_div_iff₀ hσ2]; exact hgt
  rw [abs_of_pos (by linarith)]
  exact this.le

/-! ### Common helpers -/

theorem source_coord_measurable (k : ℕ) : Measurable (fun ω : ℕ → ℝ => ω k) :=
  measurable_pi_apply k

/-- A process a.s. equal to a deterministic sequence `v_n → c` converges in probability to `c`. -/
theorem source_tendstoInMeasure_of_deterministic {P : Measure Ω} (u : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (c : ℝ) (hv : Tendsto v atTop (𝓝 c)) (hu : ∀ n, u n =ᵐ[P] fun _ => v n) :
    TendstoInMeasure P u atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [(Metric.tendsto_nhds.mp hv) ε hε] with n hn
  apply measure_mono_null (t := {ω | u n ω ≠ v n})
  · intro ω hω heq
    simp only [Set.mem_ofPred_eq] at hω heq
    rw [heq] at hω; linarith
  · rw [← ae_iff]; filter_upwards [hu n] with ω hω; simpa using hω

/-- A sequence of real processes with values a.s. equal to a deterministic `v_n ≥ c > 0` for all
`n ≥ 1` does not converge to `0` in probability. -/
theorem source_not_tendstoInMeasure_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (u : ℕ → Ω → ℝ) (c : ℝ) (hc : 0 < c) (hu : ∀ n ≥ 1, ∀ᵐ ω ∂P, c ≤ u n ω) :
    ¬ TendstoInMeasure P u atTop (0 : Ω → ℝ) := by
  intro h
  have h1 := (tendstoInMeasure_iff_dist.mp h) c hc
  have hone : ∀ n ≥ 1, (1 : ℝ≥0∞) ≤ P {x | c ≤ dist (u n x) ((0 : Ω → ℝ) x)} := by
    intro n hn
    rw [← measure_univ (μ := P)]
    apply measure_mono_ae
    filter_upwards [hu n hn] with ω hω _
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by linarith)]
    exact hω
  have := ge_of_tendsto h1 (eventually_atTop.2 ⟨1, hone⟩)
  simp at this

/-- The bounded continuous test function `x ↦ min 1 (max 0 (|x| - 2))`. -/
def sourceOutsideTwo : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 (|x| - 2)),
      continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq]
      have hx0 : 0 ≤ min 1 (max 0 (|x| - 2)) := le_min zero_le_one (le_max_left _ _)
      have hx1 : min 1 (max 0 (|x| - 2)) ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ min 1 (max 0 (|y| - 2)) := le_min zero_le_one (le_max_left _ _)
      have hy1 : min 1 (max 0 (|y| - 2)) ≤ 1 := min_le_left _ _
      rw [abs_sub_le_iff]; constructor <;> linarith)

theorem sourceOutsideTwo_apply (x : ℝ) : sourceOutsideTwo x = min 1 (max 0 (|x| - 2)) := rfl

theorem sourceOutsideTwo_gaussian_pos : 0 < ∫ x, sourceOutsideTwo x ∂(gaussianReal 0 1) := by
  have hnn : 0 ≤ (fun x => sourceOutsideTwo x) := fun x => by
    change 0 ≤ sourceOutsideTwo x
    rw [sourceOutsideTwo_apply]; exact le_min zero_le_one (le_max_left _ _)
  rw [integral_pos_iff_support_of_nonneg hnn (sourceOutsideTwo.integrable _)]
  have hsub : Set.Ioi (3 : ℝ) ⊆ Function.support (fun x => sourceOutsideTwo x) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    simp only [Function.mem_support, sourceOutsideTwo_apply]
    rw [abs_of_pos (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
    norm_num
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [pos_iff_ne_zero]
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
  simp at this

/-- A sequence `X_n` with `|X_n| ≤ 2` a.s. does not converge in law to `N(0,1)`. -/
theorem source_not_tendstoInDistribution_gaussian_of_bounded {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ 2) :
    ¬ TendstoInDistribution X atTop id (fun _ => P) (gaussianReal 0 1) := by
  intro h
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).mp h sourceOutsideTwo
  have hzero : ∀ n, ∫ ω, sourceOutsideTwo (X n ω) ∂P = 0 := by
    intro n
    apply integral_eq_zero_of_ae
    filter_upwards [hX n] with ω hω
    simp only [sourceOutsideTwo_apply, Pi.zero_apply]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  simp only [hzero, id] at ht
  exact (sourceOutsideTwo_gaussian_pos).ne (tendsto_nhds_unique tendsto_const_nhds ht)

/-! ### 2. A dominant increment can prevent the Gaussian limit -/

theorem source_geom_four (n : ℕ) : ∑ k ∈ Finset.range n, (4 : ℝ) ^ k = (4 ^ n - 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem source_geom_two (n : ℕ) : ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The product law of independent fair signs times `2^k`: `Z_k = ±2^k`. -/
def sourceDyadicSignLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun k => sourceSymmetricTwoPoint ((2 : ℝ) ^ k))

instance : IsProbabilityMeasure sourceDyadicSignLaw := by
  unfold sourceDyadicSignLaw; infer_instance

theorem sourceDyadicSign_abs (k : ℕ) :
    ∀ᵐ ω ∂sourceDyadicSignLaw, |ω k| = (2 : ℝ) ^ k := by
  have hlaw : sourceDyadicSignLaw.map (fun ω : ℕ → ℝ => ω k) =
      sourceSymmetricTwoPoint ((2 : ℝ) ^ k) := Measure.infinitePi_map_eval _ k
  have h := sourceSymmetricTwoPoint_ae ((2 : ℝ) ^ k)
  rw [← hlaw] at h
  filter_upwards [ae_of_ae_map (source_coord_measurable k).aemeasurable h] with ω hω
  rcases hω with h1 | h1 <;> rw [h1] <;> simp

/-- The coordinates `Z_k(ω) = ω_k`. -/
def sourceCoordZ : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ω k

/-- The increment filtration `σ(Z_0, …, Z_{n-1})` of the coordinates. -/
def sourceCoordFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) :=
  simpleWalkIncrementFiltration sourceCoordZ source_coord_measurable

/-- `σ_n = 2^n/√3`. -/
def sourceDyadicSigma (n : ℕ) : ℝ := 2 ^ n / Real.sqrt 3

/-- Lines 2748–2751: a dominant increment can prevent the emergence of a Gaussian limit.
For independent fair signs `Z_k = ±2^k`, `M_n = Z_0 + ⋯ + Z_{n-1}` and `σ_n = 2^n/√3`:
`M` is a square-integrable martingale, `0 < σ_n → ∞`, condition (i) holds
(`⟨M⟩_n/σ_n² = 1 - 4^{-n} → 1`), the last increment carries the share `3/4` of `σ_n²`,
the conditional Lindeberg condition (ii) fails (for `ε = 1/2` the Lindeberg sum is
`≥ 3/4` a.s. for `n ≥ 1`), and `M_n/σ_n` does not converge in law to `N(0,1)`
(`|M_n/σ_n| < √3` a.s.). -/
theorem source_dominant_increment_prevents_gaussian :
    Martingale (simpleWalkPath sourceCoordZ) sourceCoordFiltration sourceDyadicSignLaw ∧
      (∀ n, MemLp (simpleWalkPath sourceCoordZ n) 2 sourceDyadicSignLaw) ∧
      (∀ n, 0 < sourceDyadicSigma n) ∧ Tendsto sourceDyadicSigma atTop atTop ∧
      TendstoInMeasure sourceDyadicSignLaw (fun n ω => obliqueBracket sourceCoordFiltration
        sourceDyadicSignLaw (simpleWalkPath sourceCoordZ) n ω / (sourceDyadicSigma n) ^ 2)
        atTop (fun _ => 1) ∧
      (∀ n ≥ 1, ∀ᵐ ω ∂sourceDyadicSignLaw, obliqueBracketIncrement sourceCoordFiltration
        sourceDyadicSignLaw (simpleWalkPath sourceCoordZ) (n - 1) ω =
          3 / 4 * (sourceDyadicSigma n) ^ 2) ∧
      ¬ TendstoInMeasure sourceDyadicSignLaw (martingaleCltOriginalLindeberg sourceDyadicSignLaw
        sourceCoordFiltration (simpleWalkPath sourceCoordZ) sourceDyadicSigma (1 / 2)) atTop
        (0 : (ℕ → ℝ) → ℝ) ∧
      ¬ TendstoInDistribution (fun n ω => simpleWalkPath sourceCoordZ n ω / sourceDyadicSigma n)
        atTop id (fun _ => sourceDyadicSignLaw) (gaussianReal 0 1) := by
  set P := sourceDyadicSignLaw with hP
  set Z := sourceCoordZ with hZ
  set ℱ := sourceCoordFiltration with hℱ
  set M := simpleWalkPath Z with hMdef
  set σ := sourceDyadicSigma with hσdef
  have hm : ∀ k, Measurable (Z k) := source_coord_measurable
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have habs : ∀ k, ∀ᵐ ω ∂P, |Z k ω| = (2 : ℝ) ^ k := sourceDyadicSign_abs
  have hlaw (k : ℕ) : P.map (Z k) = sourceSymmetricTwoPoint ((2 : ℝ) ^ k) :=
    Measure.infinitePi_map_eval _ k
  have hmean (k : ℕ) : ∫ ω, Z k ω ∂P = 0 := by
    have h := integral_map (μ := P) (hm k).aemeasurable (f := id) aestronglyMeasurable_id
    simp only [id] at h
    rw [← h, hlaw, sourceSymmetricTwoPoint_integral]
    simp
  have h2 (k : ℕ) : MemLp (Z k) 2 P := by
    refine MemLp.of_bound (hm k).aestronglyMeasurable ((2 : ℝ) ^ k) ?_
    filter_upwards [habs k] with ω hω
    rw [Real.norm_eq_abs, hω]
  obtain ⟨-, hM, hL2, -⟩ := source_independent_sum_bracket P Z hm hi h2 hmean
  change Martingale M ℱ P at hM
  have hsq3 : 0 < Real.sqrt 3 := by positivity
  have hσsq (n : ℕ) : (σ n) ^ 2 = 4 ^ n / 3 := by
    simp only [σ, sourceDyadicSigma, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), ← pow_mul]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hσpos (n : ℕ) : 0 < σ n := by simp only [σ, sourceDyadicSigma]; positivity
  have hdelta (k : ℕ) : (fun ω => M (k + 1) ω - M k ω) = Z k := by
    funext ω; simp [M, simpleWalkPath, Finset.sum_range_succ]
  -- bracket increments are deterministic
  have hinc (k : ℕ) : obliqueBracketIncrement ℱ P M k =ᵐ[P] fun _ => (4 : ℝ) ^ k := by
    unfold obliqueBracketIncrement
    have hd2 : (fun ω => (M (k + 1) ω - M k ω) ^ 2) = fun ω => Z k ω ^ 2 := by
      funext ω; rw [← congrFun (hdelta k) ω]
    rw [hd2]
    have hc : (fun ω => Z k ω ^ 2) =ᵐ[P] fun _ => (4 : ℝ) ^ k := by
      filter_upwards [habs k] with ω hω
      rw [← sq_abs, hω, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    exact (condExp_congr_ae hc).trans (by rw [condExp_const (ℱ.le k)])
  have hbr (n : ℕ) : obliqueBracket ℱ P M n =ᵐ[P] fun _ => ((4 : ℝ) ^ n - 1) / 3 := by
    filter_upwards [ae_all_iff.mpr hinc] with ω hω
    simp only [obliqueBracket, Finset.sum_apply, hω, source_geom_four]
  -- Lindeberg sums are deterministic and `≥ 3/4`
  have hLind (n : ℕ) (hn : 1 ≤ n) :
      ∀ᵐ ω ∂P, 3 / 4 ≤ martingaleCltOriginalLindeberg P ℱ M σ (1 / 2) n ω := by
    have hk : ∀ k, P[(fun z => martingaleCltTailSquare (1 / 2 * σ n) (M (k + 1) z - M k z)) | ℱ k]
        =ᵐ[P] fun _ => martingaleCltTailSquare (1 / 2 * σ n) ((2 : ℝ) ^ k) := by
      intro k
      have hc : (fun z => martingaleCltTailSquare (1 / 2 * σ n) (M (k + 1) z - M k z)) =ᵐ[P]
          fun _ => martingaleCltTailSquare (1 / 2 * σ n) ((2 : ℝ) ^ k) := by
        filter_upwards [habs k] with ω hω
        have : M (k + 1) ω - M k ω = Z k ω := congrFun (hdelta k) ω
        rw [this]
        unfold martingaleCltTailSquare
        rw [hω, ← sq_abs, hω, abs_of_pos (pow_pos two_pos k)]
      exact (condExp_congr_ae hc).trans (by rw [condExp_const (ℱ.le k)])
    filter_upwards [ae_all_iff.mpr hk] with ω hω
    unfold martingaleCltOriginalLindeberg
    simp only [hω]
    rw [le_div_iff₀ (pow_pos (hσpos n) 2)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hterm : martingaleCltTailSquare (1 / 2 * σ (m + 1)) ((2 : ℝ) ^ m) = 4 ^ m := by
      unfold martingaleCltTailSquare
      have hlt : 1 / 2 * σ (m + 1) < |(2 : ℝ) ^ m| := by
        rw [abs_of_pos (pow_pos two_pos m)]
        simp only [σ, sourceDyadicSigma, pow_succ]
        rw [show 1 / 2 * (2 ^ m * 2 / Real.sqrt 3) = 2 ^ m / Real.sqrt 3 by ring,
          div_lt_iff₀ hsq3]
        have : 1 < Real.sqrt 3 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        nlinarith [pow_pos (two_pos (α := ℝ)) m]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    have hsingle := Finset.single_le_sum (f := fun k =>
        martingaleCltTailSquare (1 / 2 * σ (m + 1)) ((2 : ℝ) ^ k))
      (fun k _ => martingaleCltTailSquare_nonneg _ _) (Finset.self_mem_range_succ m)
    simp only [hterm] at hsingle
    rw [hσsq]
    calc 3 / 4 * (4 ^ (m + 1) / 3 : ℝ) = 4 ^ m := by rw [pow_succ]; ring
      _ ≤ _ := hsingle
  refine ⟨hM, hL2, hσpos, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [σ]
    refine Tendsto.atTop_div_const hsq3 ?_
    exact tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  · refine source_tendstoInMeasure_of_deterministic _ (fun n => 1 - (1 / 4) ^ n) 1 ?_ fun n => ?_
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_sub 1
      simpa using this
    · filter_upwards [hbr n] with ω hω
      rw [hω, hσsq, one_div_pow, div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]
      field_simp
  · intro n hn
    filter_upwards [hinc (n - 1)] with ω hω
    rw [hω, hσsq]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]; ring
  · exact source_not_tendstoInMeasure_zero _ (3 / 4) (by norm_num) hLind
  · apply source_not_tendstoInDistribution_gaussian_of_bounded
    intro n
    have hb : ∀ᵐ ω ∂P, ∀ k, |Z k ω| = (2 : ℝ) ^ k := ae_all_iff.mpr habs
    filter_upwards [hb] with ω hω
    have hMb : |M n ω| ≤ 2 ^ n := by
      calc |M n ω| ≤ ∑ k ∈ Finset.range n, |Z k ω| := Finset.abs_sum_le_sum_abs _ _
        _ = 2 ^ n - 1 := by simp only [hω, source_geom_two]
        _ ≤ 2 ^ n := by linarith
    rw [abs_div, abs_of_pos (hσpos n), div_le_iff₀ (hσpos n)]
    have h3 : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc |M n ω| ≤ 2 ^ n := hMb
      _ ≤ 2 * σ n := by
        simp only [σ, sourceDyadicSigma]
        rw [mul_div_assoc', le_div_iff₀ hsq3]
        nlinarith [pow_pos (two_pos (α := ℝ)) n]

/-! ### 3. Failure of Lindeberg alone does not exclude a Gaussian limit -/

/-- The product law of independent `Z_k ∼ N(0, 4^k)`. -/
def sourceGeomGaussLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun k => gaussianReal 0 ((4 : ℝ≥0) ^ k))

instance : IsProbabilityMeasure sourceGeomGaussLaw := by
  unfold sourceGeomGaussLaw; infer_instance

/-- `σ_n = √(max 1 ((4^n - 1)/3))`, i.e. `σ_n² = (4^n - 1)/3 = Var(M_n)` for `n ≥ 1`. -/
def sourceGeomGaussSigma (n : ℕ) : ℝ := Real.sqrt (max 1 (((4 : ℝ) ^ n - 1) / 3))

theorem sourceGeomGaussSigma_sq {n : ℕ} (hn : 1 ≤ n) :
    (sourceGeomGaussSigma n) ^ 2 = ((4 : ℝ) ^ n - 1) / 3 := by
  have h4 : (4 : ℝ) ≤ 4 ^ n := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  unfold sourceGeomGaussSigma
  rw [Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _)), max_eq_right (by linarith)]

theorem sourceGeomGaussSigma_pos (n : ℕ) : 0 < sourceGeomGaussSigma n :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- The constant `c = E(G² 1{|G| > 1})` for `G ∼ N(0,1)` is positive. -/
theorem source_gaussian_tail_const_pos :
    0 < ∫ y, martingaleCltTailSquare 1 y ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun y => martingaleCltTailSquare 1 y) (gaussianReal 0 1) := by
    have h2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    refine h2.mono' (martingaleCltTailSquare_measurable 1).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (martingaleCltTailSquare_nonneg _ _)]
    exact martingaleCltTailSquare_le _ _
  rw [integral_pos_iff_support_of_nonneg (fun y => martingaleCltTailSquare_nonneg 1 y) hint]
  have hsub : Set.Ioi (1 : ℝ) ⊆ Function.support (fun y => martingaleCltTailSquare 1 y) := by
    intro y hy
    simp only [Set.mem_Ioi] at hy
    simp only [Function.mem_support, martingaleCltTailSquare]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [abs_of_pos (by linarith)]; exact hy))]
    positivity
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [pos_iff_ne_zero]
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
  simp at this

/-- Lines 2750–2751: failure of the Lindeberg condition alone does not exclude a Gaussian
limit.  For independent `Z_k ∼ N(0, 4^k)`, `M_n = Z_0 + ⋯ + Z_{n-1}` and
`σ_n² = (4^n - 1)/3` (`n ≥ 1`; `σ_0 = 1`): `M` is a square-integrable martingale,
`0 < σ_n → ∞`, (i) holds, (ii) fails (for `ε = 1/2` the Lindeberg sum is
`≥ (3/4)·E(G² 1{|G| > 1}) > 0` a.s. for `n ≥ 1`), and yet `M_n/σ_n ∼ N(0,1)` exactly for
every `n ≥ 1`; in particular `M_n/σ_n → N(0,1)` in law. -/
theorem source_lindeberg_failure_gaussian_limit :
    Martingale (simpleWalkPath sourceCoordZ) sourceCoordFiltration sourceGeomGaussLaw ∧
      (∀ n, MemLp (simpleWalkPath sourceCoordZ n) 2 sourceGeomGaussLaw) ∧
      (∀ n, 0 < sourceGeomGaussSigma n) ∧ Tendsto sourceGeomGaussSigma atTop atTop ∧
      TendstoInMeasure sourceGeomGaussLaw (fun n ω => obliqueBracket sourceCoordFiltration
        sourceGeomGaussLaw (simpleWalkPath sourceCoordZ) n ω / (sourceGeomGaussSigma n) ^ 2)
        atTop (fun _ => 1) ∧
      ¬ TendstoInMeasure sourceGeomGaussLaw (martingaleCltOriginalLindeberg sourceGeomGaussLaw
        sourceCoordFiltration (simpleWalkPath sourceCoordZ) sourceGeomGaussSigma (1 / 2)) atTop
        (0 : (ℕ → ℝ) → ℝ) ∧
      (∀ n ≥ 1, sourceGeomGaussLaw.map
        (fun ω => simpleWalkPath sourceCoordZ n ω / sourceGeomGaussSigma n) = gaussianReal 0 1) ∧
      TendstoInDistribution (fun n ω => simpleWalkPath sourceCoordZ n ω / sourceGeomGaussSigma n)
        atTop id (fun _ => sourceGeomGaussLaw) (gaussianReal 0 1) := by
  set P := sourceGeomGaussLaw with hP
  set Z := sourceCoordZ with hZ
  set ℱ := sourceCoordFiltration with hℱ
  set M := simpleWalkPath Z with hMdef
  set σ := sourceGeomGaussSigma with hσdef
  have hm : ∀ k, Measurable (Z k) := source_coord_measurable
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hlaw (k : ℕ) : P.map (Z k) = gaussianReal 0 ((4 : ℝ≥0) ^ k) :=
    Measure.infinitePi_map_eval _ k
  have hHas (k : ℕ) : HasLaw (Z k) (gaussianReal 0 ((4 : ℝ≥0) ^ k)) P :=
    ⟨(hm k).aemeasurable, hlaw k⟩
  have hmean (k : ℕ) : ∫ ω, Z k ω ∂P = 0 := by
    have h := integral_map (μ := P) (hm k).aemeasurable (f := id) aestronglyMeasurable_id
    simp only [id] at h
    rw [← h, hlaw, integral_id_gaussianReal]
  have h2 (k : ℕ) : MemLp (Z k) 2 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := (4 : ℝ≥0) ^ k) 2
    rw [← hlaw k, memLp_map_measure_iff aestronglyMeasurable_id (hm k).aemeasurable] at h
    exact h
  have hvar (k : ℕ) : ∫ ω, Z k ω ^ 2 ∂P = (4 : ℝ) ^ k := by
    have h := integral_map (μ := P) (hm k).aemeasurable (f := fun x : ℝ => x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    rw [← h, hlaw, ← variance_of_integral_eq_zero aemeasurable_id' (by
      simp),
      variance_fun_id_gaussianReal]
    push_cast; ring
  obtain ⟨-, hM, hL2, hB⟩ := source_independent_sum_bracket P Z hm hi h2 hmean
  change Martingale M ℱ P at hM
  have hσpos : ∀ n, 0 < σ n := sourceGeomGaussSigma_pos
  -- laws of the partial sums
  have hsumlaw : ∀ n, HasLaw (M n) (gaussianReal 0 (∑ k ∈ Finset.range n, (4 : ℝ≥0) ^ k)) P := by
    intro n
    induction n with
    | zero =>
      refine ⟨(simpleWalkPath_measurable Z hm 0).aemeasurable, ?_⟩
      have : M 0 = fun _ => (0 : ℝ) := by funext ω; simp [M]
      rw [this, Measure.map_const]
      simp [gaussianReal_zero_var]
    | succ n ih =>
      have hfun : M n = ∑ k ∈ Finset.range n, Z k := by
        funext ω; simp [M, simpleWalkPath, Finset.sum_apply]
      have hind : IndepFun (M n) (Z n) P := by
        rw [hfun]
        exact hi.indepFun_finsetSum_of_notMem hm Finset.notMem_range_self
      have hsplit : M (n + 1) = M n + Z n := by
        funext ω; simp [M, simpleWalkPath, Finset.sum_range_succ]
      refine ⟨(simpleWalkPath_measurable Z hm (n + 1)).aemeasurable, ?_⟩
      rw [hsplit, gaussianReal_add_gaussianReal_of_indepFun hind ih (hHas n),
        Finset.sum_range_succ]
      simp
  have hsumR (n : ℕ) : ((∑ k ∈ Finset.range n, (4 : ℝ≥0) ^ k : ℝ≥0) : ℝ) = ((4 : ℝ) ^ n - 1) / 3 := by
    push_cast; exact source_geom_four n
  have hnorm (n : ℕ) (hn : 1 ≤ n) : P.map (fun ω => M n ω / σ n) = gaussianReal 0 1 := by
    have h := gaussianReal_div_const (hsumlaw n) (σ n)
    rw [h.map_eq]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
      rw [hsumR, sourceGeomGaussSigma_sq hn]
      have : ((4 : ℝ) ^ n - 1) / 3 ≠ 0 := by
        have : (4 : ℝ) ≤ 4 ^ n := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
        intro h0; linarith [show ((4 : ℝ) ^ n - 1) / 3 = 0 from h0]
      exact div_self this
  -- conditional Lindeberg terms are deterministic
  have hLindDet (n : ℕ) : ∀ᵐ ω ∂P, martingaleCltOriginalLindeberg P ℱ M σ (1 / 2) n ω =
      (∑ k ∈ Finset.range n, ∫ z, martingaleCltTailSquare (1 / 2 * σ n) (Z k z) ∂P) / (σ n) ^ 2 := by
    have hk : ∀ k, P[(fun z => martingaleCltTailSquare (1 / 2 * σ n) (M (k + 1) z - M k z)) | ℱ k]
        =ᵐ[P] fun _ => ∫ z, martingaleCltTailSquare (1 / 2 * σ n) (Z k z) ∂P := by
      intro k
      have hinc : (fun z => martingaleCltTailSquare (1 / 2 * σ n) (M (k + 1) z - M k z)) =
          fun z => martingaleCltTailSquare (1 / 2 * σ n) (Z k z) := by
        funext z; simp [M, simpleWalkPath, Finset.sum_range_succ]
      have hind := simpleWalkIncrement_independent_past P Z hm hi k
      have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
      rw [hb] at hind
      have hZk : Measurable[MeasurableSpace.comap (Z k) inferInstance] (Z k) := comap_measurable _
      rw [hinc]
      exact condExp_indep_eq (hm k).comap_le ((simpleWalkIncrementFiltration Z hm).le k)
        ((martingaleCltTailSquare_measurable _).comp hZk).stronglyMeasurable hind
    filter_upwards [ae_all_iff.mpr hk] with ω hω
    simp only [martingaleCltOriginalLindeberg]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hω k
  have htailInt (a : ℝ) (k : ℕ) : Integrable (fun z => martingaleCltTailSquare a (Z k z)) P := by
    refine (h2 k).integrable_sq.mono'
      ((martingaleCltTailSquare_measurable a).comp (hm k)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (martingaleCltTailSquare_nonneg _ _)]
    exact martingaleCltTailSquare_le _ _
  set c := ∫ y, martingaleCltTailSquare 1 y ∂(gaussianReal 0 1) with hc
  have hcpos : 0 < c := source_gaussian_tail_const_pos
  have hLind (n : ℕ) (hn : 1 ≤ n) :
      ∀ᵐ ω ∂P, 3 / 4 * c ≤ martingaleCltOriginalLindeberg P ℱ M σ (1 / 2) n ω := by
    filter_upwards [hLindDet n] with ω hω
    rw [hω]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hσsq := sourceGeomGaussSigma_sq hn
    have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
    -- the threshold `σ_n/2` is below `2^m`
    have hthr : 1 / 2 * σ (m + 1) ≤ 2 ^ m := by
      have hq : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hs : (σ (m + 1)) ^ 2 ≤ (2 * 2 ^ m) ^ 2 := by
        rw [hσsq, mul_pow, hq, pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) m]
      have := (pow_le_pow_iff_left₀ (hσpos _).le (by positivity) two_ne_zero).mp hs
      linarith
    -- lower bound by the last term
    have hlast : (4 : ℝ) ^ m * c ≤
        ∫ z, martingaleCltTailSquare (1 / 2 * σ (m + 1)) (Z m z) ∂P := by
      have hmono : ∫ z, martingaleCltTailSquare (2 ^ m) (Z m z) ∂P ≤
          ∫ z, martingaleCltTailSquare (1 / 2 * σ (m + 1)) (Z m z) ∂P := by
        refine integral_mono (htailInt _ m) (htailInt _ m) fun z => ?_
        unfold martingaleCltTailSquare
        split_ifs with h1 h2 <;> first | exact le_rfl | positivity | linarith
      refine le_trans (le_of_eq ?_) hmono
      have hmap := integral_map (μ := P) (hm m).aemeasurable
        (f := fun x => martingaleCltTailSquare (2 ^ m) x)
        (martingaleCltTailSquare_measurable _).aestronglyMeasurable
      rw [← hmap, hlaw]
      have hscale : gaussianReal 0 ((4 : ℝ≥0) ^ m) = (gaussianReal 0 1).map (fun y => 2 ^ m * y) := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · simp
        · ext; push_cast; rw [mul_one, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
            mul_comm]
      rw [hscale, integral_map (by fun_prop) (martingaleCltTailSquare_measurable _).aestronglyMeasurable,
        hc, ← integral_const_mul]
      congr 1; funext y
      unfold martingaleCltTailSquare
      rw [abs_mul, abs_of_pos h2m]
      by_cases hy : 1 < |y|
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy),
          ite_eq_left_of_eq_true _ _ (eq_true (by nlinarith))]
        rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm m 2]
      · have hy' : ¬ 2 ^ m < 2 ^ m * |y| := fun h => hy (by nlinarith)
        simp only [hy, hy', ite_false, mul_zero]
    have hsingle := Finset.single_le_sum (f := fun k =>
        ∫ z, martingaleCltTailSquare (1 / 2 * σ (m + 1)) (Z k z) ∂P)
      (fun k _ => integral_nonneg fun z => martingaleCltTailSquare_nonneg _ _)
      (Finset.self_mem_range_succ m)
    rw [le_div_iff₀ (pow_pos (hσpos _) 2), hσsq]
    have hb : 3 / 4 * c * (((4 : ℝ) ^ (m + 1) - 1) / 3) ≤ (4 : ℝ) ^ m * c := by
      rw [pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) m]
    linarith
  refine ⟨hM, hL2, hσpos, ?_, ?_, ?_, fun n hn => hnorm n hn, ?_⟩
  · -- `σ_n ≥ √((4^n - 1)/3) → ∞`
    have h1 : Tendsto (fun n : ℕ => ((4 : ℝ) ^ n - 1) / 3) atTop atTop := by
      apply Tendsto.atTop_div_const (by norm_num)
      have := tendsto_atTop_add_const_right atTop (-1)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
      simpa [sub_eq_add_neg] using this
    refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n => le_max_right _ _) h1)
  · refine source_tendstoInMeasure_of_deterministic _
      (fun n => (((4 : ℝ) ^ n - 1) / 3) / (σ n) ^ 2) 1 ?_ fun n => ?_
    · apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [sourceGeomGaussSigma_sq hn]
      have : (4 : ℝ) ≤ 4 ^ n := by
        calc (4 : ℝ) = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
      exact div_self (by intro h0; linarith [show ((4 : ℝ) ^ n - 1) / 3 = 0 from h0])
    · have hB' : obliqueBracket ℱ P M n =ᵐ[P]
          fun _ => ∑ k ∈ Finset.range n, ∫ ω, Z k ω ^ 2 ∂P := hB n
      filter_upwards [hB'] with ω hω
      rw [hω]
      simp only [hvar, source_geom_four]
  · exact source_not_tendstoInMeasure_zero _ (3 / 4 * c) (by positivity) hLind
  · refine ⟨fun n => by fun_prop, by fun_prop, ?_⟩
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply Subtype.ext
    simp only [Measure.map_id]
    exact hnorm n hn

end ProSto.Martingales
