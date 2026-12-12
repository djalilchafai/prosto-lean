import ProSto.Martingales.DoobMaximalSourceTheorem
import ProSto.Martingales.ConvexTransform
import ProSto.Martingales.SourceIndependentSumMartingale
import ProSto.Martingales.SourceIndependentProductMartingale
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Statement-level bindings of Doob's maximal inequality

Source: `ch-martingales.tex`, theorem `doobmaxineq` (lines 1489–1517) and the
remarks of lines 1519–1533. The running maximum `max_{0≤k≤n} X_k` is written
literally as a finite `Finset.sup'`; expectations of nonnegative quantities
and the infinite-horizon suprema are extended-valued (`∫⁻`), so no finiteness
or moment-integrability premise is added. Only the positive-submartingale
premise (or the martingale premise in the final criterion) is assumed.

The remark that the value of the optimal constant is infinite for `p = 1` is
proved by an explicit nonnegative martingale (fair doubling) whose terminal
means are all `1` while the expected running maximum is at least `n/2`.
The remark comparing with Kolmogorov's maximal inequality is formalized by
deriving that inequality for sums of independent square-integrable variables
from item (i) applied to the positive submartingale `(S_k - E S_k)^2`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The recursive running maximum is the literal finite maximum
`max_{0≤k≤n} X_k`. -/
theorem source_doob_finite_maximum_eq_sup' {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    doobFiniteMaximum X n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => X k ω) := by
  induction n with
  | zero => simp [doobFiniteMaximum]
  | succ n ih =>
    apply le_antisymm
    · change max (doobFiniteMaximum X n ω) (X (n + 1) ω) ≤ _
      refine max_le ?_ (Finset.le_sup' (fun k => X k ω) (by simp))
      rw [ih]
      exact Finset.sup'_le _ _ fun k hk => Finset.le_sup' (fun k => X k ω)
        (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    · refine Finset.sup'_le _ _ fun k hk => ?_
      change X k ω ≤ max (doobFiniteMaximum X n ω) (X (n + 1) ω)
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with h | h
      · exact le_max_of_le_left (doobSource_coordinate_le_maximum X ω k n (by omega))
      · subst h; exact le_max_right _ _

/-- Source lines 1490–1491: a nonnegative convex function of a martingale
(with integrable coordinates, as in the course lemma `marcvx`) is a positive
submartingale, hence an instance of the theorem's premise. -/
theorem source_doob_convex_positive_example
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (φ : ℝ → ℝ) (hconv : ConvexOn ℝ univ φ) (hpos : ∀ x, 0 ≤ φ x)
    (hint : ∀ n, Integrable (fun ω => φ (M n ω)) μ) :
    Submartingale (fun n ω => φ (M n ω)) ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] (fun ω => φ (M n ω)) :=
  ⟨convex_transform_of_martingale μ ℱ M φ hM hconv hint,
    fun _ => ae_of_all _ fun _ => hpos _⟩

/-- Source item (i), lines 1493–1498, with the literal finite maximum. -/
theorem source_doob_maximal_tail
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    μ.real {ω | r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω)} ≤
        (∫ ω, X n ω * Set.indicator {ω | r ≤ (Finset.range (n + 1)).sup'
          Finset.nonempty_range_add_one (fun k => X k ω)} (fun _ => (1 : ℝ)) ω ∂μ) / r ∧
      (∫ ω, X n ω * Set.indicator {ω | r ≤ (Finset.range (n + 1)).sup'
          Finset.nonempty_range_add_one (fun k => X k ω)} (fun _ => (1 : ℝ)) ω ∂μ) / r ≤
        (∫ ω, X n ω ∂μ) / r := by
  have h := doobSource_finite_probability_bounds μ ℱ X hX hNonneg n r hr
  simp only [source_doob_finite_maximum_eq_sup'] at h
  exact h

private theorem max_rpow_of_nonneg {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    max a b ^ p = max (a ^ p) (b ^ p) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow ha h hp)]
  · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow hb h hp)]

private theorem finite_maximum_rpow {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω)
    (hω : ∀ k, 0 ≤ X k ω) (p : ℝ) (hp : 0 ≤ p) (n : ℕ) :
    doobFiniteMaximum (fun k ω => X k ω ^ p) n ω = doobFiniteMaximum X n ω ^ p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change max _ _ = (max _ _) ^ p
    rw [ih, max_rpow_of_nonneg ((hω 0).trans (doobSource_coordinate_le_maximum X ω 0 n
      (Nat.zero_le n))) (hω _) hp]

/-- Source item (ii), lines 1499–1504: for every `n` and real `p>1`,
`max_k E(X_k^p) ≤ E(max_k X_k^p) ≤ (p/(p-1))^p E(X_n^p)` in `[0,∞]`. -/
theorem source_doob_maximal_finite_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (Finset.range (n + 1)).sup (fun k => ∫⁻ ω, ENNReal.ofReal (X k ω ^ p) ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => X k ω ^ p)) ∂μ ∧
      (∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => X k ω ^ p)) ∂μ) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  have hae : (fun ω => ENNReal.ofReal ((Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k => X k ω ^ p))) =ᵐ[μ]
      fun ω => ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) := by
    filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
    rw [← source_doob_finite_maximum_eq_sup' (fun k ω => X k ω ^ p),
      finite_maximum_rpow X ω hω p (by linarith)]
  rw [lintegral_congr_ae hae]
  exact doobSource_finite_moment_bounds μ ℱ X hX hNonneg n p hp

/-- The extended supremum `sup_n X_n^p` equals the `p`-th power of
`sup_n X_n` on nonnegative paths. -/
private theorem supremum_rpow_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω)
    (hω : ∀ k, 0 ≤ X k ω) (p : ℝ) (hp : 0 < p) :
    doobSourceSupremum X ω ^ p = ⨆ n, ENNReal.ofReal (X n ω ^ p) := by
  have h := (ENNReal.orderIsoRpow p hp).map_iSup (fun n => ENNReal.ofReal (X n ω))
  simp only [ENNReal.orderIsoRpow_apply] at h
  rw [doobSourceSupremum, h]
  exact iSup_congr fun n => ENNReal.ofReal_rpow_of_nonneg (hω n) hp.le

/-- Source lines 1505–1510 (displayed infinite-horizon bounds), with
`E(sup_n X_n^p)` the extended expectation of `sup_n X_n^p`. -/
theorem source_doob_maximal_infinite_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (p : ℝ) (hp : 1 < p) :
    (⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ≤
        ∫⁻ ω, ⨆ n, ENNReal.ofReal (X n ω ^ p) ∂μ ∧
      (∫⁻ ω, ⨆ n, ENNReal.ofReal (X n ω ^ p) ∂μ) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  have hae : (fun ω => ⨆ n, ENNReal.ofReal (X n ω ^ p)) =ᵐ[μ]
      fun ω => doobSourceSupremum X ω ^ p := by
    filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
    exact (supremum_rpow_eq X ω hω p (by linarith)).symm
  rw [lintegral_congr_ae hae]
  exact doobSource_infinite_moment_bounds μ ℱ X hX hNonneg p hp

/-- Source lines 1511–1515: for a positive submartingale or a martingale and
real `p>1`, boundedness in `Lᵖ` is equivalent to domination
`sup_n |X_n| ∈ Lᵖ`; the supremum is taken in `[0,∞]`, and equivalently it is
almost surely finite with real version in `Lᵖ`. -/
theorem source_doob_bounded_iff_dominated
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hCase : (Submartingale X ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] X n) ∨ Martingale X ℱ μ)
    (p : ℝ) (hp : 1 < p) :
    ((∃ C : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) ↔
      MemLp (fun ω => ⨆ n, ENNReal.ofReal |X n ω|) (ENNReal.ofReal p) μ) ∧
    ((∃ C : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) ↔
      (∀ᵐ ω ∂μ, (⨆ n, ENNReal.ofReal |X n ω|) < ∞) ∧
      MemLp (fun ω => ⨆ n, |X n ω|) (ENNReal.ofReal p) μ) := by
  have hCase' : Martingale X ℱ μ ∨ (Submartingale X ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] X n) := hCase.symm
  exact ⟨doobSource_bounded_iff_absolute_supremum_memLp μ ℱ X hCase' p hp,
    doobSource_bounded_iff_real_absolute_supremum μ ℱ X hCase' p hp⟩

/-- Source lines 1523–1524: `p/(p-1)` is the Hölder conjugate of `p>1`, and
`(p/(p-1))^p = 4` when `p = 2`. -/
theorem source_doob_holder_conjugate_and_p_two (p : ℝ) (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) ∧ ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by
  refine ⟨Real.HolderConjugate.conjExponent hp, ?_⟩
  rw [Real.rpow_two]; norm_num

/-- Source lines 1529–1533: Doob's item (i) applied to the positive
submartingale `(S_k - E S_k)^2` gives Kolmogorov's maximal inequality for the
partial sums `S_k = X_0 + ⋯ + X_{k-1}` of independent square-integrable
variables (no identical distribution needed). -/
theorem source_kolmogorov_maximal_from_doob
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (h2 : ∀ n, MemLp (X n) 2 P) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    P.real {ω | ∃ k ∈ Finset.range (n + 1),
        r ≤ |(∑ j ∈ Finset.range k, X j ω) - ∫ ω', ∑ j ∈ Finset.range k, X j ω' ∂P|} ≤
      variance (fun ω => ∑ j ∈ Finset.range n, X j ω) P / r ^ 2 := by
  let c : ℕ → ℝ := fun j => ∫ ω, X j ω ∂P
  let Y : ℕ → Ω → ℝ := fun j ω => X j ω - c j
  have hmY : ∀ j, Measurable (Y j) := fun j => (hm j).sub measurable_const
  have hiY : iIndepFun Y P :=
    hi.comp (fun j x => x - c j) (fun j => measurable_id.sub measurable_const)
  have hIY : ∀ j, Integrable (Y j) P :=
    fun j => ((h2 j).integrable one_le_two).sub (integrable_const _)
  have hmean : ∀ j, ∫ ω, Y j ω ∂P = 0 := fun j => by
    simp only [Y, c]
    rw [integral_sub ((h2 j).integrable one_le_two) (integrable_const _)]
    simp
  obtain ⟨-, -, -, -, -, -, hmart, -, -⟩ :=
    source_independent_sum_martingale P Y hmY hiY hIY 0 0 hmean
  let Mc : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, Y j ω
  set F := Filtration.natural (fun n ω => simpleWalkPath Y n ω + 0)
    (fun n => ((simpleWalkPath_measurable Y hmY n).add measurable_const).stronglyMeasurable)
  have hMc : Martingale Mc F P := by
    have he : (fun n ω => simpleWalkPath Y n ω + 0 - (n : ℝ) * 0) = Mc := by
      funext k ω; simp [Mc, simpleWalkPath]
    rw [← he]; exact hmart
  have hL2 : ∀ k, MemLp (Mc k) 2 P := fun k => by
    have : Mc k = ∑ j ∈ Finset.range k, Y j := by funext ω; simp [Mc]
    rw [this]; exact memLp_finsetSum' _ fun j _ => (h2 j).sub (memLp_const _)
  have hsub := source_doob_convex_positive_example P F Mc hMc (fun x => x ^ 2)
    (Even.convexOn_pow even_two) (fun x => sq_nonneg x) (fun k => (hL2 k).integrable_sq)
  have hb := (doobSource_finite_probability_bounds P F (fun k ω => Mc k ω ^ 2) hsub.1 hsub.2
    n (r ^ 2) (by positivity))
  have hsum : ∀ k ω, Mc k ω = (∑ j ∈ Finset.range k, X j ω) -
      ∫ ω', ∑ j ∈ Finset.range k, X j ω' ∂P := fun k ω => by
    simp only [Mc, Y, c, Finset.sum_sub_distrib]
    rw [integral_finsetSum _ fun j _ => (h2 j).integrable one_le_two]
  have hevent : {ω | ∃ k ∈ Finset.range (n + 1),
      r ≤ |(∑ j ∈ Finset.range k, X j ω) - ∫ ω', ∑ j ∈ Finset.range k, X j ω' ∂P|} =
      {ω | r ^ 2 ≤ doobFiniteMaximum (fun k ω => Mc k ω ^ 2) n ω} := by
    rw [← doobSource_crossed_eq_maximum]
    ext ω
    simp only [doobCrossedBy, Set.mem_ofPred_eq, ← hsum]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [sq_le_sq, abs_of_pos hr]
  have hvar : variance (fun ω => ∑ j ∈ Finset.range n, X j ω) P =
      ∫ ω, Mc n ω ^ 2 ∂P := by
    rw [variance_eq_integral (Finset.measurable_sum _ fun j _ => hm j).aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hsum])
  rw [hevent, hvar]
  exact hb.1.trans hb.2

/-- Source lines 1525–1527 (`p = 1` part) / census target
`Doob-no-finite-L1-constant`: there is a positive martingale with
`E(X_n) = 1` for all `n` but `E(max_{k≤n} X_k) ≥ n/2`, so no finite constant
`C` satisfies `E(max_{k≤n} X_k) ≤ C E(X_n)` for all `n`. -/
theorem source_doob_no_finite_L1_constant :
    ∃ (P : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure P) (F : Filtration ℕ inferInstance)
      (X : ℕ → (ℕ → Fin 2) → ℝ), Martingale X F P ∧ Submartingale X F P ∧
      (∀ n, 0 ≤ᵐ[P] X n) ∧ (∀ n, (∫ ω, X n ω ∂P) = 1) ∧
      (∀ n, Integrable (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω)) P) ∧
      (∀ n : ℕ, (n : ℝ) / 2 ≤ ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω) ∂P) ∧
      Tendsto (fun n => ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω) ∂P) atTop atTop ∧
      ∀ C : ℝ, ¬ ∀ n, (∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω) ∂P) ≤ C * ∫ ω, X n ω ∂P := by
  let p : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  let μ := bernoulliMeasure (0 : Fin 2) 1 p
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let g := fun i : Fin 2 => if i = 0 then (0 : ℝ) else 2
  let Y := fun n (ω : ℕ → Fin 2) => g (ω n)
  have hm n : Measurable (Y n) := (measurable_of_countable g).comp (measurable_pi_apply n)
  have hi : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => g)
      (fun _ => measurable_of_countable g)
  have hl n : HasLaw (fun ω : ℕ → Fin 2 => ω n) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).hasLaw
  have hI n : Integrable (Y n) P :=
    (hl n).integrable_comp (integrable_bernoulliMeasure _ _ p g)
  have hmean n : (∫ ω, Y n ω ∂P) = 1 := by
    change (∫ ω, g ((fun ω : ℕ → Fin 2 => ω n) ω) ∂P) = 1
    have h := (hl n).integral_comp (f := g) (measurable_of_countable g).aestronglyMeasurable
    rw [show (fun ω : ℕ → Fin 2 => g (ω n)) = g ∘ (fun ω => ω n) from rfl, h]
    norm_num [μ, integral_bernoulliMeasure, g, p, unitInterval.coe_symm_eq]
  have hn n : 0 ≤ᵐ[P] Y n := ae_of_all P fun ω => by dsimp [Y, g]; split_ifs <;> norm_num
  let X := sourceIndependentProduct Y 1
  have hXm n : Measurable (X n) :=
    Measurable.const_mul (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun (j : Fin n) _ => hm j.val) 1
  let F := Filtration.natural X (fun n => (hXm n).stronglyMeasurable)
  obtain ⟨h0, hrec, hiX, _, _, hmart⟩ := source_independent_product_martingale P Y hm hi hI hn
    1 1 zero_lt_one zero_lt_one hmean
  have hMF : Martingale X F P := by simpa only [one_pow, div_one] using hmart
  have hYval : ∀ n ω, Y n ω = 0 ∨ Y n ω = 2 := fun n ω => by
    dsimp [Y, g]; split_ifs <;> simp
  have hXnn : ∀ n ω, 0 ≤ X n ω := fun n ω => by
    simp only [X, sourceIndependentProduct, one_mul]
    exact Finset.prod_nonneg fun j _ => by rcases hYval j ω with h | h <;> rw [h]; norm_num
  have hfirst n : (∫ ω, X n ω ∂P) = 1 := by
    have h := hMF.setIntegral_eq (Nat.zero_le n) (s := univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ, show X 0 = fun _ => 1 from funext h0, integral_const,
      probReal_univ, one_smul] using h.symm
  -- the lower process `D n = ∑_{k<n} (X_k - X_{k+1}/2)`
  let D : ℕ → (ℕ → Fin 2) → ℝ := fun n ω => ∑ k ∈ Finset.range n, (X k ω - X (k + 1) ω / 2)
  have hinv : ∀ ω n, D n ω + X n ω ≤ doobFiniteMaximum X n ω ∧ (X n ω = 0 ∨ D n ω = 0) := by
    intro ω n
    induction n with
    | zero => simp [D, doobFiniteMaximum]
    | succ n ih =>
      obtain ⟨hle, hor⟩ := ih
      have hD : D (n + 1) ω = D n ω + (X n ω - X (n + 1) ω / 2) := by
        simp only [D, Finset.sum_range_succ]
      have hmax : doobFiniteMaximum X (n + 1) ω = max (doobFiniteMaximum X n ω) (X (n + 1) ω) :=
        rfl
      have hrec' : X (n + 1) ω = X n ω * Y n ω := hrec n ω
      rw [hD, hmax, hrec']
      rcases hYval n ω with hy | hy <;> rw [hy]
      · refine ⟨?_, Or.inl (by ring)⟩
        exact le_max_of_le_left (by linarith)
      · rcases hor with hx | hd
        · refine ⟨?_, Or.inl (by rw [hx]; ring)⟩
          rw [hx]; exact le_max_of_le_left (by linarith)
        · refine ⟨?_, Or.inr (by rw [hd]; ring)⟩
          rw [hd]; exact le_max_of_le_right (by ring_nf; rfl)
  have hDle : ∀ n ω, D n ω ≤ doobFiniteMaximum X n ω := fun n ω => by
    linarith [(hinv ω n).1, hXnn n ω]
  have hDint : ∀ n, ∫ ω, D n ω ∂P = (n : ℝ) / 2 := fun n => by
    show ∫ ω, ∑ k ∈ Finset.range n, (X k ω - X (k + 1) ω / 2) ∂P = _
    have hIk : ∀ k ∈ Finset.range n, Integrable (fun ω => X k ω - X (k + 1) ω / 2) P :=
      fun k _ => (hiX k).sub ((hiX (k + 1)).div_const 2)
    rw [integral_finsetSum _ hIk]
    have : ∀ k ∈ Finset.range n, ∫ ω, (X k ω - X (k + 1) ω / 2) ∂P = 1 / 2 := fun k _ => by
      rw [integral_sub (hiX k) ((hiX (k + 1)).div_const 2), integral_div, hfirst, hfirst]
      norm_num
    rw [Finset.sum_congr rfl this]; simp; ring
  have hMaxInt : ∀ n, Integrable (doobFiniteMaximum X n) P := by
    intro n
    induction n with
    | zero => exact hiX 0
    | succ n ih => exact ih.sup (hiX (n + 1))
  have hDI : ∀ n, Integrable (D n) P := fun n =>
    integrable_finsetSum _ fun k _ => (hiX k).sub ((hiX (k + 1)).div_const 2)
  have hsup : ∀ n, (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => X k ω)) = doobFiniteMaximum X n := fun n => by
    funext ω; exact (source_doob_finite_maximum_eq_sup' X n ω).symm
  have hlow : ∀ n : ℕ, (n : ℝ) / 2 ≤ ∫ ω, doobFiniteMaximum X n ω ∂P := fun n => by
    rw [← hDint n]
    exact integral_mono (hDI n) (hMaxInt n) (hDle n)
  have htend : Tendsto (fun n => ∫ ω, doobFiniteMaximum X n ω ∂P) atTop atTop :=
    tendsto_atTop_mono hlow (Tendsto.atTop_div_const (by norm_num)
      tendsto_natCast_atTop_atTop)
  refine ⟨P, inferInstance, F, X, hMF, hMF.submartingale,
    fun n => ae_of_all _ (hXnn n), hfirst, ?_, ?_, ?_, ?_⟩
  · intro n; rw [hsup]; exact hMaxInt n
  · intro n; rw [hsup]; exact hlow n
  · simp only [hsup]; exact htend
  · intro C hC
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop C).exists
    have := hC n
    rw [hsup, hfirst, mul_one] at this
    linarith

end ProSto.Martingales
