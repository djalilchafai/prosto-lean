import ProSto.Markov.SourceAbsorptionLeastSolutions
import ProSto.Markov.FosterPositiveHitFirstStep
import ProSto.Markov.NaturalPositivePaths
import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.OneWayAccessibilityTransientSource

/-! Birth-and-death chains on ℕ (`se:vie`), ch-markov.tex lines 3906–3949:
the kernel `P(x,·)=q(x)δ_{x-1}+r(x)δ_x+p(x)δ_{x+1}`, its irreducibility, the
hitting system of `0`, the explicit solution through
`γ(x)=q(1)⋯q(x)/(p(1)⋯p(x))`, the return formula at `0`, the recurrence
criterion `∑γ=∞`, and the ratio tests. -/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The birth-and-death kernel of line 3912. The `x-1` branch is written
`y+1=x` so that no truncated subtraction occurs. -/
def birthDeathKernel (p q r : ℕ → ℝ) (x y : ℕ) : ℝ≥0∞ :=
  (if y + 1 = x then ENNReal.ofReal (q x) else 0) +
    (if y = x then ENNReal.ofReal (r x) else 0) +
      (if y = x + 1 then ENNReal.ofReal (p x) else 0)

/-- The standing hypotheses of line 3908: `p,q,r : ℕ → [0,1]`, `p+q+r=1`, `q(0)=0`. -/
structure BirthDeathParams (p q r : ℕ → ℝ) : Prop where
  p_nonneg : ∀ x, 0 ≤ p x
  q_nonneg : ∀ x, 0 ≤ q x
  r_nonneg : ∀ x, 0 ≤ r x
  sum_one : ∀ x, p x + q x + r x = 1
  q_zero : q 0 = 0

/-- `γ(0)=1`, `γ(x)=q(1)⋯q(x)/(p(1)⋯p(x))`. -/
def birthDeathGamma (p q : ℕ → ℝ) (x : ℕ) : ℝ :=
  (∏ i ∈ Finset.range x, q (i + 1)) / ∏ i ∈ Finset.range x, p (i + 1)

theorem BirthDeathParams.le_one {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) (x : ℕ) :
    p x ≤ 1 ∧ q x ≤ 1 ∧ r x ≤ 1 := by
  have := h.sum_one x; have := h.p_nonneg x; have := h.q_nonneg x; have := h.r_nonneg x
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem tsum_pred_ite (x : ℕ) (c : ℝ≥0∞) :
    (∑' y : ℕ, if y + 1 = x then c else 0) = if x = 0 then 0 else c := by
  cases x with
  | zero => simp
  | succ k =>
    have : (fun y : ℕ => if y + 1 = k + 1 then c else 0) = fun y => if y = k then c else 0 := by
      funext y; simp
    rw [this, tsum_ite_eq]; simp

/-- Lines 3914–3921: the case formula of `P(x,y)`. -/
theorem birthDeathKernel_cases (p q r : ℕ → ℝ) (x y : ℕ) :
    birthDeathKernel p q r x y =
      if y + 1 = x then ENNReal.ofReal (q x) else
        if y = x then ENNReal.ofReal (r x) else
          if y = x + 1 then ENNReal.ofReal (p x) else 0 := by
  unfold birthDeathKernel
  by_cases h1 : y + 1 = x
  · have h2 : y ≠ x := by omega
    have h3 : y ≠ x + 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : y = x
    · have h3 : y ≠ x + 1 := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

/-- Line 3908–3913: under the standing hypotheses the kernel is stochastic and
`P(x,·)=q(x)δ_{x-1}+r(x)δ_x+p(x)δ_{x+1}` as a measure (for `x=0` the
first term vanishes since `q(0)=0`). -/
theorem birthDeathKernel_rows_and_measure {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) :
    (∀ x, ∑' y, birthDeathKernel p q r x y = 1) ∧
    ∀ x, transitionRowMeasure (birthDeathKernel p q r) x =
      ENNReal.ofReal (q x) • Measure.dirac (x - 1) + ENNReal.ofReal (r x) • Measure.dirac x +
        ENNReal.ofReal (p x) • Measure.dirac (x + 1) := by
  constructor
  · intro x
    simp only [birthDeathKernel, ENNReal.tsum_add, tsum_pred_ite, tsum_ite_eq]
    have hq : (if x = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (q x)) = ENNReal.ofReal (q x) := by
      split_ifs with hx
      · subst hx; rw [h.q_zero, ENNReal.ofReal_zero]
      · rfl
    rw [hq, ← ENNReal.ofReal_add (h.q_nonneg x) (h.r_nonneg x),
      ← ENNReal.ofReal_add (add_nonneg (h.q_nonneg x) (h.r_nonneg x)) (h.p_nonneg x)]
    rw [show q x + r x + p x = p x + q x + r x by ring, h.sum_one x, ENNReal.ofReal_one]
  · intro x
    apply Measure.ext_of_singleton
    intro y
    rw [source_transitionRowMeasure_singleton]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.indicator, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
    unfold birthDeathKernel
    by_cases h1 : y + 1 = x
    · have e1 : x - 1 = y := by omega
      have e2 : x ≠ y := by omega
      have e3 : x + 1 ≠ y := by omega
      have e4 : y ≠ x := by omega
      have e5 : y ≠ x + 1 := by omega
      simp [h1, e1, e2, e3, e4, e5]
    · by_cases h2 : y = x
      · subst h2
        have e3 : y + 1 ≠ y := by omega
        by_cases hy : y = 0
        · subst hy; simp [h.q_zero]
        · have e1 : y - 1 ≠ y := by omega
          simp [h1, e1, e3]
      · by_cases h3 : y = x + 1
        · subst h3
          have e1 : x - 1 ≠ x + 1 := by omega
          have e2 : x ≠ x + 1 := by omega
          have e0 : x + 1 + 1 ≠ x := by omega
          simp [e0, e1, e2]
        · have e1 : x - 1 ≠ y ∨ x = 0 := by omega
          have e2 : x ≠ y := Ne.symm h2
          have e3 : x + 1 ≠ y := Ne.symm h3
          rcases e1 with e1 | e1
          · simp [h1, h2, h3, e1, e2, e3]
          · subst e1; simp [h1, h2, h3, e2, e3, h.q_zero]

/-- Line 3906–3907: birth-and-death kernels vanish when `|x-y|>1`, and
conversely every stochastic kernel on ℕ vanishing for `|x-y|>1` is the
birth-and-death kernel of `p(x)=P(x,x+1)`, `q(x)=P(x,x-1)` (`q(0)=0`),
`r(x)=P(x,x)`, which satisfy the standing hypotheses. -/
theorem birthDeath_nearest_neighbor_characterization :
    (∀ p q r : ℕ → ℝ, ∀ x y : ℕ, (x + 1 < y ∨ y + 1 < x) → birthDeathKernel p q r x y = 0) ∧
    ∀ K : ℕ → ℕ → ℝ≥0∞, (∀ x, ∑' y, K x y = 1) →
      (∀ x y : ℕ, (x + 1 < y ∨ y + 1 < x) → K x y = 0) →
      let p := fun x => (K x (x + 1)).toReal
      let q := fun x => if x = 0 then 0 else (K x (x - 1)).toReal
      let r := fun x => (K x x).toReal
      BirthDeathParams p q r ∧ K = birthDeathKernel p q r := by
  constructor
  · intro p q r x y hxy
    unfold birthDeathKernel
    have h1 : ¬ y + 1 = x := by omega
    have h2 : ¬ y = x := by omega
    have h3 : ¬ y = x + 1 := by omega
    simp [h1, h2, h3]
  · intro K hK hnear p q r
    have hfin (x y : ℕ) : K x y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans_eq (hK x))
    have heq : K = birthDeathKernel p q r := by
      funext x y
      rw [birthDeathKernel_cases]
      by_cases h1 : y + 1 = x
      · subst h1; simp [q, ENNReal.ofReal_toReal (hfin _ _)]
      · by_cases h2 : y = x
        · subst h2; simp [r, ENNReal.ofReal_toReal (hfin _ _)]
        · by_cases h3 : y = x + 1
          · subst h3; simp [h1, p, ENNReal.ofReal_toReal (hfin _ _)]
          · simp only [h1, h2, h3, if_false]
            exact hnear x y (by omega)
    refine ⟨?_, heq⟩
    have hrow (x : ℕ) : ∑' y, birthDeathKernel p q r x y = 1 := heq ▸ hK x
    refine ⟨fun x => ENNReal.toReal_nonneg, fun x => ?_, fun x => ENNReal.toReal_nonneg, fun x => ?_, by simp [q]⟩
    · dsimp [q]; split_ifs <;> simp
    · have hq0 : ∀ x, 0 ≤ q x := fun x => by dsimp [q]; split_ifs <;> simp
      have hh := hrow x
      simp only [birthDeathKernel, ENNReal.tsum_add, tsum_pred_ite, tsum_ite_eq] at hh
      have hq' : (if x = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (q x)) = ENNReal.ofReal (q x) := by
        split_ifs with hx
        · subst hx; simp [q]
        · rfl
      rw [hq', ← ENNReal.ofReal_add (hq0 x) ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_add (add_nonneg (hq0 x) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg] at hh
      have := (ENNReal.ofReal_eq_one.mp hh)
      linarith

/-- Line 3925–3926: `p>0` on ℕ and `q>0` on ℕ* give irreducibility. -/
theorem birthDeath_irreducible {p q r : ℕ → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < x → 0 < q x) :
    ∀ x y, sourceKernelLeads (birthDeathKernel p q r) x y := by
  apply naturalNearestNeighbor_irreducible
  · intro x
    unfold birthDeathKernel
    simp [ENNReal.ofReal_pos.mpr (hp x)]
  · intro x
    unfold birthDeathKernel
    simp [ENNReal.ofReal_pos.mpr (hq (x + 1) (by omega))]

/-- The row action `∑_y P(x,y)v(y)=q(x)v(x-1)+r(x)v(x)+p(x)v(x+1)`. -/
theorem birthDeathKernel_row_action {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) (v : ℕ → ℝ≥0∞) (x : ℕ) :
    ∑' y, birthDeathKernel p q r x y * v y =
      ENNReal.ofReal (q x) * v (x - 1) + ENNReal.ofReal (r x) * v x + ENNReal.ofReal (p x) * v (x + 1) := by
  simp only [birthDeathKernel, add_mul, ite_mul, zero_mul, ENNReal.tsum_add]
  rw [tsum_ite_eq, tsum_ite_eq]
  congr 2
  cases x with
  | zero => simp [h.q_zero]
  | succ k =>
    have : (fun y : ℕ => if y + 1 = k + 1 then ENNReal.ofReal (q (k + 1)) * v y else 0) =
        fun y => if y = k then ENNReal.ofReal (q (k + 1)) * v k else 0 := by
      funext y; by_cases hy : y = k <;> simp [hy]
    rw [this, tsum_ite_eq]; simp

/-- Lines 3926–3929: the hitting probability `a_{0}(x)=P^x(T_0<∞)` is the
least nonnegative solution of the system of `th:abs` (here in the explicit
three-term form), and is the actual probability for every chain started at
`x` with kernel `P`. -/
theorem birthDeath_hitting_least_solution {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) :
    let K := birthDeathKernel p q r
    let hK := (birthDeathKernel_rows_and_measure h).1
    let a := sourceFirstHitProbability K hK {0}
    IsLeast {v : ℕ → ℝ≥0∞ | v 0 = 1 ∧ ∀ x, 0 < x →
      v x = ENNReal.ofReal (q x) * v (x - 1) + ENNReal.ofReal (r x) * v x + ENNReal.ofReal (p x) * v (x + 1)} a ∧
    IsLeast {v : ℕ → ℝ≥0∞ | ∀ x, v x = if x ∈ ({0} : Set ℕ) then 1 else ∑' y, K x y * v y} a := by
  intro K hK a
  let S0 := finiteSetCanonicalSourceProcess K hK 0
  have hl : IsLeast {v : ℕ → ℝ≥0∞ | ∀ x, v x = if x ∈ ({0} : Set ℕ) then 1 else ∑' y, K x y * v y} a := by
    have := hitting_probability_least_solution S0 ({0} : Set ℕ)
    exact this
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hl⟩
  · have := hl.1 0; simpa using this
  · intro x hx
    have := hl.1 x
    rw [if_neg (by simp; omega), birthDeathKernel_row_action h] at this
    exact this
  · intro v hv
    apply hl.2
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hv.1]
    · rw [if_neg (by simpa using hx), birthDeathKernel_row_action h]
      exact hv.2 x (Nat.pos_of_ne_zero hx)

/-- Line 3928–3929: `a_{0}(x)=P^x(T_0<∞)` for every actual chain started at
`x` with kernel `P`, on an arbitrary sample space. -/
theorem birthDeath_hitting_actual_process {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω ℕ) (x : ℕ)
    (hx : S.initialLaw = constructCmPointInitialLaw x) (hS : S.transition = birthDeathKernel p q r) :
    S.measure {ω | sourcePathFirstHit ({0} : Set ℕ) (S.trajectory ω) < ⊤} =
      sourceFirstHitProbability (birthDeathKernel p q r) (birthDeathKernel_rows_and_measure h).1 {0} x :=
  (absorption_source_process_values S _ _ {0} x hx hS).1

/-- Line 3929–3930: a real solution satisfies `a(0)=1` and
`(a(x+1)-a(x))p(x)=(a(x)-a(x-1))q(x)` for `x>0`. -/
theorem birthDeath_solution_flux {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) (a : ℕ → ℝ)
    (h0 : a 0 = 1) (heq : ∀ x, 0 < x → a x = q x * a (x - 1) + r x * a x + p x * a (x + 1)) :
    a 0 = 1 ∧ ∀ x, 0 < x → (a (x + 1) - a x) * p x = (a x - a (x - 1)) * q x := by
  refine ⟨h0, fun x hx => ?_⟩
  have e := heq x hx
  have s := h.sum_one x
  have : a x = (p x + q x + r x) * a x := by rw [s, one_mul]
  nlinarith [this, e]

theorem birthDeathGamma_zero (p q : ℕ → ℝ) : birthDeathGamma p q 0 = 1 := by
  simp [birthDeathGamma]

theorem birthDeathGamma_succ (p q : ℕ → ℝ) (hp : ∀ x, 0 < x → 0 < p x) (x : ℕ) :
    birthDeathGamma p q (x + 1) = birthDeathGamma p q x * q (x + 1) / p (x + 1) := by
  unfold birthDeathGamma
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  have h1 : (∏ i ∈ Finset.range x, p (i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hp (i + 1) (by omega)).ne')
  have h2 : p (x + 1) ≠ 0 := (hp (x + 1) (by omega)).ne'
  field_simp

theorem birthDeathGamma_pos (p q : ℕ → ℝ) (hp : ∀ x, 0 < x → 0 < p x) (hq : ∀ x, 0 < x → 0 < q x)
    (x : ℕ) : 0 < birthDeathGamma p q x := by
  unfold birthDeathGamma
  exact div_pos (Finset.prod_pos (fun i _ => hq (i + 1) (by omega)))
    (Finset.prod_pos (fun i _ => hp (i + 1) (by omega)))

/-- Lines 3930–3932: for every real solution and every `x` (the source states
`x>0`; the identity also holds at `x=0`),
`a(x+1)=1+(γ(0)+⋯+γ(x))(a(1)-1)`. -/
theorem birthDeath_solution_explicit {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hp : ∀ x, 0 < x → 0 < p x) (a : ℕ → ℝ)
    (h0 : a 0 = 1) (heq : ∀ x, 0 < x → a x = q x * a (x - 1) + r x * a x + p x * a (x + 1)) (x : ℕ) :
    a (x + 1) = 1 + (∑ y ∈ Finset.range (x + 1), birthDeathGamma p q y) * (a 1 - 1) := by
  have hflux := (birthDeath_solution_flux h a h0 heq).2
  have hd : ∀ y, a (y + 1) - a y = birthDeathGamma p q y * (a 1 - a 0) := by
    intro y
    induction y with
    | zero => simp [birthDeathGamma_zero]
    | succ y ih =>
      have hf := hflux (y + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hf
      have hpy := hp (y + 1) (by omega)
      rw [birthDeathGamma_succ p q hp, show birthDeathGamma p q y * q (y + 1) / p (y + 1) * (a 1 - a 0) =
        (birthDeathGamma p q y * (a 1 - a 0)) * q (y + 1) / p (y + 1) by ring, ← ih]
      field_simp
      linarith
  have htel : a (x + 1) - a 0 = ∑ y ∈ Finset.range (x + 1), (a (y + 1) - a y) :=
    (Finset.sum_range_sub a (x + 1)).symm
  rw [Finset.sum_congr rfl (fun y _ => hd y), ← Finset.sum_mul, h0] at htel
  linarith

private theorem gamma_summable_iff_tsum_ne_top (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    Summable g ↔ (∑' x, ENNReal.ofReal (g x)) ≠ ⊤ := by
  have e : (fun x => ENNReal.ofReal (g x)) = fun x => ((g x).toNNReal : ℝ≥0∞) := rfl
  rw [e, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp only [Real.coe_toNNReal _ (hg _)]

/-- The hitting probabilities are finite reals satisfying the three-term system. -/
theorem birthDeath_hitting_real {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) :
    let a := sourceFirstHitProbability (birthDeathKernel p q r) (birthDeathKernel_rows_and_measure h).1 {0}
    (∀ x, a x ≤ 1) ∧ (a 0).toReal = 1 ∧ ∀ x, 0 < x →
      (a x).toReal = q x * (a (x - 1)).toReal + r x * (a x).toReal + p x * (a (x + 1)).toReal := by
  intro a
  have hle (x : ℕ) : a x ≤ 1 := prob_le_one
  have hfin (x : ℕ) : a x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle x)
  have hsol := (birthDeath_hitting_least_solution h).1.1
  have h0' : a 0 = 1 := hsol.1
  refine ⟨hle, by rw [h0']; simp, fun x hx => ?_⟩
  have e := congrArg ENNReal.toReal (hsol.2 x hx)
  have f1 := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (x - 1)) (a := ENNReal.ofReal (q x))
  have f2 := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x) (a := ENNReal.ofReal (r x))
  have f3 := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (x + 1)) (a := ENNReal.ofReal (p x))
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f2⟩) f3, ENNReal.toReal_add f1 f2] at e
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.p_nonneg _), ENNReal.toReal_ofReal (h.q_nonneg _),
    ENNReal.toReal_ofReal (h.r_nonneg _)] at e
  exact e

/-- Line 3933–3934: if `∑γ=∞`, every real solution with values in `[0,1]`
has `a(1)=1`, hence is identically `1`; in particular `a_{0}(x)=1` for all `x`. -/
theorem birthDeath_hitting_divergent {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < x → 0 < q x)
    (hdiv : (∑' x, ENNReal.ofReal (birthDeathGamma p q x)) = ⊤) :
    (∀ a : ℕ → ℝ, a 0 = 1 → (∀ x, 0 < x → a x = q x * a (x - 1) + r x * a x + p x * a (x + 1)) →
      (∀ x, 0 ≤ a (x + 1) ∧ a (x + 1) ≤ 1) → a 1 = 1 ∧ ∀ x, a x = 1) ∧
    ∀ x, sourceFirstHitProbability (birthDeathKernel p q r) (birthDeathKernel_rows_and_measure h).1 {0} x = 1 := by
  have hp' : ∀ x, 0 < x → 0 < p x := fun x _ => hp x
  have hg0 : ∀ x, 0 ≤ birthDeathGamma p q x := fun x => (birthDeathGamma_pos p q hp' hq x).le
  have hns : ¬ Summable (birthDeathGamma p q) := by
    rw [gamma_summable_iff_tsum_ne_top _ hg0]; exact fun h' => h' hdiv
  have key : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ x, 0 < x → a x = q x * a (x - 1) + r x * a x + p x * a (x + 1)) →
      (∀ x, 0 ≤ a (x + 1) ∧ a (x + 1) ≤ 1) → a 1 = 1 ∧ ∀ x, a x = 1 := by
    intro a h0 heq hb
    have ha1 : a 1 = 1 := by
      by_contra hne
      have hlt : a 1 < 1 := lt_of_le_of_ne (by simpa using (hb 0).2) hne
      apply hns
      apply summable_of_sum_range_le hg0 (c := 1 / (1 - a 1))
      intro n
      cases n with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact div_nonneg zero_le_one (by linarith)
      | succ n =>
        have e := birthDeath_solution_explicit h hp' a h0 heq n
        have := (hb n).1
        rw [le_div_iff₀ (by linarith)]
        nlinarith
    refine ⟨ha1, fun x => ?_⟩
    cases x with
    | zero => exact h0
    | succ x => rw [birthDeath_solution_explicit h hp' a h0 heq x, ha1]; ring
  refine ⟨key, ?_⟩
  obtain ⟨hle, h0, heq⟩ := birthDeath_hitting_real h
  have := (key _ h0 heq (fun x => ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle (x + 1))⟩)).2
  intro x
  have hx := this x
  have hfin : sourceFirstHitProbability (birthDeathKernel p q r) (birthDeathKernel_rows_and_measure h).1 {0} x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle x)
  rw [← ENNReal.ofReal_toReal hfin, hx, ENNReal.ofReal_one]

/-- Line 3935–3937: if `∑γ<∞`, the minimal solution is
`a_{0}(x)=∑_{y≥x}γ(y)/∑_{y≥0}γ(y)`. -/
theorem birthDeath_hitting_convergent {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < x → 0 < q x)
    (hconv : (∑' x, ENNReal.ofReal (birthDeathGamma p q x)) < ⊤) (x : ℕ) :
    sourceFirstHitProbability (birthDeathKernel p q r) (birthDeathKernel_rows_and_measure h).1 {0} x =
      ENNReal.ofReal ((∑' y, birthDeathGamma p q (y + x)) / ∑' y, birthDeathGamma p q y) := by
  have hp' : ∀ x, 0 < x → 0 < p x := fun x _ => hp x
  let γ := birthDeathGamma p q
  have hg0 : ∀ x, 0 ≤ γ x := fun x => (birthDeathGamma_pos p q hp' hq x).le
  have hs : Summable γ := (gamma_summable_iff_tsum_ne_top _ hg0).2 hconv.ne
  set SG := ∑' y, γ y with hSG
  have hSG1 : 1 ≤ SG := by
    have := hs.sum_le_tsum (Finset.range 1) (fun i _ => hg0 i)
    simpa [γ, birthDeathGamma_zero] using this
  have hSGpos : 0 < SG := by linarith
  let T : ℕ → ℝ := fun x => ∑' y, γ (y + x)
  have hT (x : ℕ) : T x = SG - ∑ y ∈ Finset.range x, γ y := by
    have := hs.sum_add_tsum_nat_add x
    dsimp [T]; linarith
  have hTsucc (x : ℕ) : T x = γ x + T (x + 1) := by
    rw [hT, hT, Finset.sum_range_succ]; ring
  have hT0 (x : ℕ) : 0 ≤ T x := tsum_nonneg (fun y => hg0 _)
  let v : ℕ → ℝ := fun x => T x / SG
  have hv0 : v 0 = 1 := by simp [v, hT, div_self hSGpos.ne']
  have hγrel (x : ℕ) (hx : 0 < x) : γ x * p x = γ (x - 1) * q x := by
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    simp only [γ, Nat.add_sub_cancel]
    rw [birthDeathGamma_succ p q hp']
    field_simp [(hp (k + 1)).ne']
  have hveq (x : ℕ) (hx : 0 < x) : v x = q x * v (x - 1) + r x * v x + p x * v (x + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    simp only [Nat.add_sub_cancel, v]
    have e1 := hTsucc k
    have e2 := hTsucc (k + 1)
    have e3 := hγrel (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at e3
    have s := h.sum_one (k + 1)
    have hTeq : T (k + 1) = q (k + 1) * T k + r (k + 1) * T (k + 1) + p (k + 1) * T (k + 1 + 1) := by
      linear_combination (-q (k + 1)) * e1 + p (k + 1) * e2 + e3 + (-T (k + 1)) * s
    field_simp
    linear_combination hTeq
  -- minimality
  let a := sourceFirstHitProbability (birthDeathKernel p q r) (birthDeathKernel_rows_and_measure h).1 {0}
  have hmin := (birthDeath_hitting_least_solution h).1.2
  have hvsol : (fun x => ENNReal.ofReal (v x)) ∈ {v : ℕ → ℝ≥0∞ | v 0 = 1 ∧ ∀ x, 0 < x →
      v x = ENNReal.ofReal (q x) * v (x - 1) + ENNReal.ofReal (r x) * v x + ENNReal.ofReal (p x) * v (x + 1)} := by
    refine ⟨by simp [hv0], fun x hx => ?_⟩
    have hvn (y : ℕ) : 0 ≤ v y := div_nonneg (hT0 y) hSGpos.le
    show ENNReal.ofReal (v x) = _
    conv_lhs => rw [hveq x hx]
    have m1 := mul_nonneg (h.q_nonneg x) (hvn (x - 1))
    have m2 := mul_nonneg (h.r_nonneg x) (hvn x)
    have m3 := mul_nonneg (h.p_nonneg x) (hvn (x + 1))
    rw [ENNReal.ofReal_add (add_nonneg m1 m2) m3, ENNReal.ofReal_add m1 m2,
      ENNReal.ofReal_mul (h.q_nonneg x), ENNReal.ofReal_mul (h.r_nonneg x), ENNReal.ofReal_mul (h.p_nonneg x)]
  have hle := hmin hvsol
  obtain ⟨hle1, h0, heq⟩ := birthDeath_hitting_real h
  let A : ℕ → ℝ := fun x => (a x).toReal
  have hA := birthDeath_solution_explicit h hp' A h0 heq
  -- upper bound on A 1
  have hA1le : A 1 ≤ v 1 := by
    have := hle 1
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (hT0 1) hSGpos.le) this
  have hv1 : v 1 = 1 - 1 / SG := by
    simp only [v, hT, Finset.sum_range_one, γ, birthDeathGamma_zero]
    field_simp
  -- lower bound on A 1
  have hA1ge : 1 - 1 / SG ≤ A 1 := by
    have hlim : Tendsto (fun n => 1 + (∑ y ∈ Finset.range (n + 1), γ y) * (A 1 - 1)) atTop
        (𝓝 (1 + SG * (A 1 - 1))) := by
      apply Tendsto.const_add
      apply Tendsto.mul_const
      exact hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hnn : ∀ n, 0 ≤ 1 + (∑ y ∈ Finset.range (n + 1), γ y) * (A 1 - 1) := by
      intro n; rw [← hA n]; exact ENNReal.toReal_nonneg
    have h1 := ge_of_tendsto' hlim hnn
    have : 1 - A 1 ≤ 1 / SG := by rw [le_div_iff₀ hSGpos]; nlinarith
    linarith
  have hA1 : A 1 = v 1 := le_antisymm hA1le (hv1 ▸ hA1ge)
  have hAv : ∀ x, A x = v x := by
    intro x
    cases x with
    | zero => rw [hv0]; exact h0
    | succ x =>
      rw [hA x, hA1, hv1]
      simp only [v, hT]
      field_simp
      ring
  have hfin : a x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 x)
  change a x = _
  rw [← ENNReal.ofReal_toReal hfin]
  exact congrArg ENNReal.ofReal (hAv x)

/-- First-step formula for actual positive-hit probabilities on any countable
space: `P^x(T^*_y<∞)=∑_z P(x,z) P^z(T_y<∞)`. -/
theorem canonicalReturnProbability_firstStep {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x y : E) :
    canonicalReturnProbability K hK x y = ∑' z, K x z * sourceFirstHitProbability K hK {y} z := by
  let G : Set (ℕ → E) := {ω | ∃ n, ω n = y}
  have hG : MeasurableSet G := by
    have : G = ⋃ n, {ω : ℕ → E | ω n = y} := by ext ω; simp [G]
    rw [this]
    exact MeasurableSet.iUnion fun n => (measurableSet_singleton y).preimage (measurable_pi_apply n)
  have hev : firstHitAtYEvent (actualFirstReturn y) y = (fun ω : ℕ → E => fun i => ω (i + 1)) ⁻¹' G := by
    rw [actualFirstHitEvent_eq_positiveVisit]
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, G]
    constructor
    · rintro ⟨n, hn, hy⟩
      exact ⟨n - 1, by rw [Nat.sub_add_cancel hn]; exact hy⟩
    · rintro ⟨n, hy⟩
      exact ⟨n + 1, by omega, hy⟩
  have hf : Measurable (G.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hG
  have hshift : Measurable (fun ω : ℕ → E => fun i => ω (i + 1)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1))
  unfold canonicalReturnProbability returnProbability
  rw [hev, ← lintegral_indicator_one (hshift hG)]
  change (∫⁻ ω, ((fun ω : ℕ → E => fun i => ω (i + 1)) ⁻¹' G).indicator 1 ω ∂(canonicalSourceLawFrom K hK x).measure) = _
  rw [show ((fun ω : ℕ → E => fun i => ω (i + 1)) ⁻¹' G).indicator (1 : (ℕ → E) → ℝ≥0∞) =
      fun ω => G.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => ω (i + 1)) from by
    funext ω; rfl]
  rw [canonical_lintegral_shift_one_eq_tsum K hK x _ hf]
  apply tsum_congr
  intro z
  congr 1
  rw [lintegral_indicator_const hG 1, one_mul]
  have := (absorption_source_process_values (finiteSetCanonicalSourceProcess K hK z) K hK {y} z rfl rfl).1
  rw [← this]
  change _ = (canonicalSourceLawFrom K hK z).measure {ω | sourcePathFirstHit {y} ω < ⊤}
  rw [← everHitSet_eq_firstHit_finite]
  rfl

/-- Lines 3938–3942: `P^0(T^*_0<∞)=P(0,0)+P(0,1)P^1(T^*_0<∞)`, with
`P(0,0)+P(0,1)=1`, `P(0,1)=p(0)>0`, and
`P^1(T^*_0<∞)=P^1(T_0<∞)=a_{0}(1)`. -/
theorem birthDeath_return_formula {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) (hp0 : 0 < p 0) :
    let K := birthDeathKernel p q r
    let hK := (birthDeathKernel_rows_and_measure h).1
    let a := sourceFirstHitProbability K hK {0}
    canonicalReturnProbability K hK 0 0 = K 0 0 + K 0 1 * canonicalReturnProbability K hK 1 0 ∧
    K 0 0 + K 0 1 = 1 ∧ K 0 1 = ENNReal.ofReal (p 0) ∧ 0 < K 0 1 ∧
    canonicalReturnProbability K hK 1 0 = a 1 ∧
    canonicalReturnProbability K hK 0 0 = K 0 0 + K 0 1 * a 1 := by
  intro K hK a
  have hsol := (birthDeath_hitting_least_solution h).1.1
  have ha0 : a 0 = 1 := hsol.1
  have hK00 : K 0 0 = ENNReal.ofReal (r 0) := by simp [K, birthDeathKernel_cases]
  have hK01 : K 0 1 = ENNReal.ofReal (p 0) := by simp [K, birthDeathKernel_cases]
  have hret1 : canonicalReturnProbability K hK 1 0 = a 1 := by
    rw [canonicalReturnProbability_firstStep, birthDeathKernel_row_action h]
    exact (hsol.2 1 (by omega)).symm
  have hret0 : canonicalReturnProbability K hK 0 0 = K 0 0 + K 0 1 * a 1 := by
    rw [canonicalReturnProbability_firstStep, birthDeathKernel_row_action h]
    change ENNReal.ofReal (q 0) * a (0 - 1) + ENNReal.ofReal (r 0) * a 0 + ENNReal.ofReal (p 0) * a (0 + 1) = _
    rw [h.q_zero, ENNReal.ofReal_zero, zero_mul, zero_add, ha0, mul_one, hK00, hK01]
  have hsum : K 0 0 + K 0 1 = 1 := by
    rw [hK00, hK01, ← ENNReal.ofReal_add (h.r_nonneg 0) (h.p_nonneg 0)]
    have := h.sum_one 0
    rw [h.q_zero] at this
    rw [show r 0 + p 0 = 1 by linarith, ENNReal.ofReal_one]
  refine ⟨by rw [hret0, hret1], hsum, hK01, by rw [hK01]; exact ENNReal.ofReal_pos.mpr hp0, hret1, hret0⟩

/-- Lines 3942–3946: `P` is recurrent iff `a_{0}(1)=1` iff `∑γ=∞`
(under `p>0` on ℕ and `q>0` on ℕ*); otherwise every state is transient. -/
theorem birthDeath_recurrence_criterion {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < x → 0 < q x) :
    let K := birthDeathKernel p q r
    let hK := (birthDeathKernel_rows_and_measure h).1
    let a := sourceFirstHitProbability K hK {0}
    ((∀ x, sourceStateRecurrent K hK x) ↔ a 1 = 1) ∧
    (a 1 = 1 ↔ (∑' x, ENNReal.ofReal (birthDeathGamma p q x)) = ⊤) ∧
    ((∀ x, sourceStateRecurrent K hK x) ↔ (∑' x, ENNReal.ofReal (birthDeathGamma p q x)) = ⊤) ∧
    ((∑' x, ENNReal.ofReal (birthDeathGamma p q x)) < ⊤ → ∀ x, sourceStateTransient K hK x) := by
  intro K hK a
  obtain ⟨_, hsum, _, hpos, _, hret0⟩ := birthDeath_return_formula h (hp 0)
  have hirr := birthDeath_irreducible (r := r) hp hq
  have hle1 : a 1 ≤ 1 := prob_le_one
  have h0 : sourceStateRecurrent K hK 0 ↔ a 1 = 1 := by
    unfold sourceStateRecurrent
    rw [hret0]
    have hK00f : K 0 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)
    have hK01f : K 0 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)
    constructor
    · intro e
      have e1 : K 0 0 + K 0 1 * a 1 = K 0 0 + K 0 1 := e.trans hsum.symm
      have e2 := (ENNReal.add_right_inj hK00f).1 e1
      exact (ENNReal.mul_right_inj hpos.ne' hK01f).1 (e2.trans (mul_one _).symm)
    · intro e
      have e' : a 1 = 1 := e
      show K 0 0 + K 0 1 * a 1 = 1
      rw [e', mul_one, hsum]
  have hall : (∀ x, sourceStateRecurrent K hK x) ↔ sourceStateRecurrent K hK 0 :=
    ⟨fun H => H 0, fun H x => sourceStateRecurrent_of_leads K hK H (hirr 0 x)⟩
  have hp' : ∀ x, 0 < x → 0 < p x := fun x _ => hp x
  have hg0 : ∀ x, 0 ≤ birthDeathGamma p q x := fun x => (birthDeathGamma_pos p q hp' hq x).le
  have hcrit : a 1 = 1 ↔ (∑' x, ENNReal.ofReal (birthDeathGamma p q x)) = ⊤ := by
    constructor
    · intro e
      by_contra hne
      have hconv := lt_top_iff_ne_top.mpr hne
      have hf := birthDeath_hitting_convergent h hp hq hconv 1
      have hs : Summable (birthDeathGamma p q) := (gamma_summable_iff_tsum_ne_top _ hg0).2 hne
      have hsplit := hs.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, birthDeathGamma_zero] at hsplit
      have hpos : 0 < ∑' y, birthDeathGamma p q y := by
        have := hs.sum_le_tsum (Finset.range 1) (fun i _ => hg0 i)
        simp [birthDeathGamma_zero] at this; linarith
      change a 1 = _ at hf
      rw [e] at hf
      have := (ENNReal.ofReal_eq_one.mp hf.symm)
      rw [div_eq_one_iff_eq hpos.ne'] at this
      linarith
    · intro e
      exact (birthDeath_hitting_divergent h hp hq e).2 1
  refine ⟨hall.trans h0, hcrit, (hall.trans h0).trans hcrit, fun hconv x => ?_⟩
  have hnot : ¬ sourceStateRecurrent K hK x := by
    intro hx
    have := (h0.1 (sourceStateRecurrent_of_leads K hK hx (hirr x 0)))
    exact (lt_top_iff_ne_top.mp hconv) (hcrit.1 this)
  exact lt_of_le_of_ne (canonicalReturnProbability_le_one K hK x x) hnot

/-- Lines 3947–3949: recurrence when `liminf q(x)/p(x) > 1` and transience
when `limsup q(x)/p(x) < 1`, the ratios being taken in `[0,∞]`. -/
theorem birthDeath_ratio_tests {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < x → 0 < q x) :
    let K := birthDeathKernel p q r
    let hK := (birthDeathKernel_rows_and_measure h).1
    let ρ : ℕ → ℝ≥0∞ := fun x => ENNReal.ofReal (q x) / ENNReal.ofReal (p x)
    (1 < Filter.liminf ρ atTop → ∀ x, sourceStateRecurrent K hK x) ∧
    (Filter.limsup ρ atTop < 1 → ∀ x, sourceStateTransient K hK x) := by
  intro K hK ρ
  have crit := birthDeath_recurrence_criterion h hp hq
  have hp' : ∀ x, 0 < x → 0 < p x := fun x _ => hp x
  let γ := birthDeathGamma p q
  have hg0 : ∀ x, 0 ≤ γ x := fun x => (birthDeathGamma_pos p q hp' hq x).le
  have hρ (x : ℕ) : ρ x = ENNReal.ofReal (q x / p x) := (ENNReal.ofReal_div_of_pos (hp x)).symm
  have hstep (x : ℕ) : γ (x + 1) = γ x * (q (x + 1) / p (x + 1)) := by
    simp only [γ]; rw [birthDeathGamma_succ p q hp']; ring
  constructor
  · intro hl
    obtain ⟨c, hc1, hc2⟩ := exists_between hl
    have hctop : c ≠ ⊤ := ne_top_of_lt hc2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hc2)
    have hc' : 1 < c.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hctop).2 hc1
      simpa using this
    have hratio (x : ℕ) (hx : N ≤ x) : c.toReal < q x / p x := by
      have := hN x hx
      rw [hρ] at this
      exact (ENNReal.lt_ofReal_iff_toReal_lt hctop).1 this
    have hgrow (m : ℕ) : γ (N + 1) ≤ γ (N + 1 + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show N + 1 + (m + 1) = N + 1 + m + 1 by ring, hstep (N + 1 + m)]
        have hr := hratio (N + 1 + m + 1) (by omega)
        calc γ (N + 1) ≤ γ (N + 1 + m) := ih
          _ = γ (N + 1 + m) * 1 := (mul_one _).symm
          _ ≤ γ (N + 1 + m) * (q (N + 1 + m + 1) / p (N + 1 + m + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (hg0 _)
    have hγN : 0 < γ (N + 1) := birthDeathGamma_pos p q hp' hq _
    apply (crit.2.2.1).2
    by_contra hne
    have hs : Summable γ := (gamma_summable_iff_tsum_ne_top _ hg0).2 hne
    have ht := (hs.comp_injective (add_right_injective (N + 1))).tendsto_atTop_zero
    have : ∀ᶠ m in atTop, γ (N + 1) / 2 < γ (N + 1 + m) :=
      Filter.Eventually.of_forall (fun m => lt_of_lt_of_le (by linarith) (hgrow m))
    have hev := (ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < γ (N + 1) / 2)))
    obtain ⟨m, hm1, hm2⟩ := (this.and hev).exists
    exact absurd hm2 (not_lt.mpr hm1.le)
  · intro hl
    obtain ⟨c, hc1, hc2⟩ := exists_between hl
    have hctop : c ≠ ⊤ := ne_top_of_lt hc2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hc1)
    have hc' : c.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hctop ENNReal.one_ne_top).2 hc2
      simpa using this
    have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    have hratio (x : ℕ) (hx : N ≤ x) : q x / p x < c.toReal := by
      have := hN x hx
      rw [hρ] at this
      exact (ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg (h.q_nonneg x) (hp x).le) hctop).1 this
    have hdecay (m : ℕ) : γ (N + m) ≤ γ N * c.toReal ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show N + (m + 1) = N + m + 1 by ring, hstep (N + m), pow_succ]
        have hr := hratio (N + m + 1) (by omega)
        have := hg0 (N + m)
        have hq' : 0 ≤ q (N + m + 1) / p (N + m + 1) := div_nonneg (h.q_nonneg _) (hp _).le
        calc γ (N + m) * (q (N + m + 1) / p (N + m + 1)) ≤ (γ N * c.toReal ^ m) * c.toReal :=
              mul_le_mul ih hr.le hq' (mul_nonneg (hg0 N) (pow_nonneg hc0 m))
          _ = γ N * (c.toReal ^ m * c.toReal) := by ring
    have hsN : Summable (fun m => γ (m + N)) := by
      have hb (m : ℕ) : γ (m + N) ≤ γ N * c.toReal ^ m := by
        have := hdecay m
        rwa [Nat.add_comm N m] at this
      exact Summable.of_nonneg_of_le (fun m => hg0 _) hb
        ((summable_geometric_of_lt_one hc0 hc').mul_left (γ N))
    have hs : Summable γ := (summable_nat_add_iff (f := γ) N).1 hsN
    have hconv : (∑' x, ENNReal.ofReal (birthDeathGamma p q x)) < ⊤ :=
      lt_top_iff_ne_top.mpr ((gamma_summable_iff_tsum_ne_top _ hg0).1 hs)
    exact crit.2.2.2 hconv

end ProSto.Markov
