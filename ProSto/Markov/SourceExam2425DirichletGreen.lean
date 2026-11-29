import ProSto.Markov.SourceExam2425DirichletForced

/-! Examen ProSto 2024–2025, exercice 2, question 3 and its solution: the Green
function of the domain, `G_D(x,y) = E^x(#{0 ≤ k < τ : X_k = y})`, satisfies
`G_D = -L^{-1}` on `𝓕 ≅ ℝ^D` (the printed solution's `G_D = L^{-1}` has the
wrong sign). -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- `G_D(x,y)`: mean number of visits to `y`, starting from `x`, before the
first entrance `τ` into `∂D` (an extended nonnegative expectation). -/
def exam2425Green (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (x y : E) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' k : ℕ, (if (k : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω ∧ ω k = y
    then (1 : ℝ≥0∞) else 0) ∂homogeneousMarkovPathMeasure K hrow x

/-- Indicator data `1_{y}` on `D`. -/
def exam2425Indicator (D : Set E) (y : E) : D → ℝ := fun z => if z.val = y then 1 else 0

theorem exam2425_forcingSum_indicator (F D : Set E) (y : E) (hy : y ∈ D) (ω : ℕ → E) :
    exam2425ForcingSum F D (exam2425Indicator D y) ω =
      ∑ k ∈ Finset.range (sourceDirichletHitIndex F ω), (if ω k = y then (1:ℝ) else 0) := by
  unfold exam2425ForcingSum
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ω k ∈ D
  · simp [sourceDirichletExtend, hk, exam2425Indicator]
  · have : ω k ≠ y := fun h => hk (h ▸ hy)
    simp [sourceDirichletExtend, hk, this]

/-- The Green function is finite and equals the expectation of the actual
visit count, computed through the forcing sum with data `1_y`. -/
theorem exam2425Green_eq (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E)
    (hD : D.Finite) (hB : (sourceOuterBoundary K D).Finite) (x : E)
    (hτx : ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) (y : E) (hy : y ∈ D) :
    exam2425Green K hrow D x y = ENNReal.ofReal (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D
      (exam2425Indicator D y) ω ∂homogeneousMarkovPathMeasure K hrow x) ∧
    exam2425Green K hrow D x y < ⊤ ∧
    (exam2425Green K hrow D x y).toReal = ∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D
      (exam2425Indicator D y) ω ∂homogeneousMarkovPathMeasure K hrow x := by
  let P := homogeneousMarkovPathMeasure K hrow x
  let N := exam2425ForcingSum (sourceOuterBoundary K D) D (exam2425Indicator D y)
  have hint : Integrable N P := exam2425_forcingSum_integrable P _ D hB hD _ hτx
  have hnn : 0 ≤ᵐ[P] N := ae_of_all _ fun ω => by
    simp only [Pi.zero_apply, N, exam2425_forcingSum_indicator _ D y hy]
    exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have heq : exam2425Green K hrow D x y = ∫⁻ ω, ENNReal.ofReal (N ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [exam2425_firstHit_finite_ae P _ hτx] with ω hf
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hf
    simp only [N, exam2425_forcingSum_indicator _ D y hy,
      exam2425_hitIndex_of_firstHit _ ω t ht.symm, ← ht]
    rw [tsum_eq_sum (s := Finset.range t) (fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      have : ¬ ((k : WithTop ℕ) < (t : WithTop ℕ)) := by
        intro hlt; have : k < t := by exact_mod_cast hlt
        omega
      simp [this])]
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : WithTop ℕ) < (t : WithTop ℕ) := WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk)
    by_cases hky : ω k = y <;> simp [hky, hk']
  have h1 : exam2425Green K hrow D x y = ENNReal.ofReal (∫ ω, N ω ∂P) := by
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine ⟨h1, h1 ▸ ENNReal.ofReal_lt_top, ?_⟩
  rw [h1, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Question 3: `G_D(x,y)`, the mean number of visits to `y ∈ D` before leaving
`D` starting from `x ∈ D̄`, is finite and is the expectation of the actual count
`∑_{0≤k<τ} 1_{X_k = y}`. -/
theorem source_exam2425_dirichlet_green_mean_visits (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (x : E) (hx : x ∈ D ∪ sourceOuterBoundary K D) (y : E) (hy : y ∈ D) :
    exam2425Green K hrow D x y = ∫⁻ ω, ∑' k : ℕ,
      (if (k : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω ∧ ω k = y
        then (1 : ℝ≥0∞) else 0) ∂homogeneousMarkovPathMeasure K hrow x ∧
    exam2425Green K hrow D x y < ⊤ ∧
    (exam2425Green K hrow D x y).toReal = ∫ ω,
      ∑ k ∈ Finset.range (sourceDirichletHitIndex (sourceOuterBoundary K D) ω),
        (if ω k = y then (1:ℝ) else 0) ∂homogeneousMarkovPathMeasure K hrow x := by
  obtain ⟨-, h2, h3⟩ := exam2425Green_eq K hrow D hD hB x (hτ x hx) y hy
  refine ⟨rfl, h2, h3.trans ?_⟩
  congr 1
  funext ω
  exact exam2425_forcingSum_indicator _ D y hy ω

theorem exam2425_forcingSum_neg (F D : Set E) (g : D → ℝ) (ω : ℕ → E) :
    exam2425ForcingSum F D (fun z => -g z) ω = -exam2425ForcingSum F D g ω := by
  unfold exam2425ForcingSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ω k ∈ D <;> simp [sourceDirichletExtend, hk]

/-- Pointwise decomposition `∑_{k<τ} g(X_k) = ∑_{y ∈ D} g(y) #{k < τ : X_k = y}`. -/
theorem exam2425_forcingSum_decompose (F D : Set E) (hD : D.Finite) (g : D → ℝ) (ω : ℕ → E) :
    exam2425ForcingSum F D g ω = ∑ y ∈ hD.toFinset, sourceDirichletExtend D g y *
      exam2425ForcingSum F D (exam2425Indicator D y) ω := by
  have hpt (z : E) : sourceDirichletExtend D g z =
      ∑ y ∈ hD.toFinset, sourceDirichletExtend D g y * (if z = y then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have hz : z ∉ D := fun hz => h (hD.mem_toFinset.mpr hz)
      simp [sourceDirichletExtend, hz]
  unfold exam2425ForcingSum
  rw [Finset.sum_congr rfl (fun k _ => hpt (ω k)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hyD : y ∈ D := hD.mem_toFinset.mp hy
  by_cases hk : ω k ∈ D
  · simp [sourceDirichletExtend, hk, exam2425Indicator, eq_comm]
  · have : ω k ≠ y := fun h => hk (h ▸ hyD)
    simp [sourceDirichletExtend, hk, this]

/-- The solution of question 1 with `h ≡ 0`, `g = -1_{y}`. -/
def exam2425GreenColumn (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (y : E) : E → ℝ :=
  exam2425ForcedSolution K hrow D 0 (fun z => -exam2425Indicator D y z)

/-- Solution, question 3: with `h ≡ 0` and `g = -1_{y}`, `f(x) = G_D(x,y)`; hence
`-L G_D(·,y) = 1_{y}` on `D` and `G_D(·,y) = 0` on `∂D`. -/
theorem source_exam2425_dirichlet_green_column (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) (y : E) (hy : y ∈ D) :
    (∀ x ∈ D ∪ sourceOuterBoundary K D,
      exam2425GreenColumn K hrow D y x = (exam2425Green K hrow D x y).toReal) ∧
    (∀ x : D, -((∑ z ∈ (hD.union hB).toFinset, (K x z).toReal * (exam2425Green K hrow D z y).toReal) -
        (exam2425Green K hrow D x y).toReal) = if x.val = y then 1 else 0) ∧
    (∀ z ∈ sourceOuterBoundary K D, exam2425Green K hrow D z y = 0) := by
  obtain ⟨_, hfB, hfD⟩ := source_exam2425_dirichlet_forced_existence K hrow D hD hB hτ 0
    (fun z => -exam2425Indicator D y z)
  have hcol : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      exam2425GreenColumn K hrow D y x = (exam2425Green K hrow D x y).toReal := by
    intro x hx
    rw [(exam2425Green_eq K hrow D hD hB x (hτ x hx) y hy).2.2]
    unfold exam2425GreenColumn exam2425ForcedSolution
    congr 1
    funext ω
    have h0 : sourceDirichletExitPayoff (sourceOuterBoundary K D) (0 : sourceOuterBoundary K D → ℝ) ω = 0 := by
      simp [sourceDirichletExitPayoff, sourceDirichletExtend]
    rw [exam2425ForcedPayoff, h0, exam2425_forcingSum_neg]
    ring
  have hzero : ∀ z ∈ sourceOuterBoundary K D, exam2425Green K hrow D z y = 0 := by
    intro z hz
    have h1 := hcol z (Or.inr hz)
    have h2 := hfB ⟨z, hz⟩
    change exam2425GreenColumn K hrow D y z = 0 at h2
    have hfin := (exam2425Green_eq K hrow D hD hB z (hτ z (Or.inr hz)) y hy).2.1
    rw [h2] at h1
    exact (ENNReal.toReal_eq_zero_iff _).mp h1.symm |>.resolve_right hfin.ne
  refine ⟨hcol, fun x => ?_, hzero⟩
  have h := hfD x
  change (∑ z ∈ (hD.union hB).toFinset, (K x z).toReal * exam2425GreenColumn K hrow D y z) -
    exam2425GreenColumn K hrow D y x = -exam2425Indicator D y x at h
  rw [Finset.sum_congr rfl (fun z hz => by rw [hcol z ((hD.union hB).mem_toFinset.mp hz)]),
    hcol x (Or.inl x.prop)] at h
  rw [h]
  simp [exam2425Indicator]

/-- Question 3: as operators on `𝓕 ≅ ℝ^D`, `G_D = -L^{-1}` (with `L = P - I`
restricted to `D × D`, the action of `L` on functions vanishing on `∂D`). -/
theorem source_exam2425_dirichlet_green_inverse (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) :
    letI : Fintype D := hD.fintype
    let L : Matrix D D ℝ := fun x y => (K x y).toReal - if x = y then 1 else 0
    let G : Matrix D D ℝ := fun x y => (exam2425Green K hrow D x y).toReal
    L * G = -1 ∧ (-L) * G = 1 ∧ G * (-L) = 1 ∧ IsUnit L ∧ G = -L⁻¹ := by
  let : Fintype D := hD.fintype
  intro L G
  have hLG : L * G = -1 := by
    ext x y
    obtain ⟨hcol, hgen, hzero⟩ := source_exam2425_dirichlet_green_column K hrow D hD hB hτ y y.prop
    have h := hgen x
    have hsub : (∑ z ∈ (hD.union hB).toFinset, (K x z).toReal * (exam2425Green K hrow D z y).toReal) =
        ∑ z ∈ hD.toFinset, (K x z).toReal * (exam2425Green K hrow D z y).toReal := by
      symm
      apply Finset.sum_subset
      · intro z hz; simp only [Set.Finite.mem_toFinset] at hz ⊢; exact Or.inl hz
      · intro z hz hzD
        simp only [Set.Finite.mem_toFinset] at hz hzD
        rw [hzero z (hz.resolve_left hzD)]; simp
    rw [hsub, Finset.sum_subtype hD.toFinset (fun z => hD.mem_toFinset)
      (fun z => (K x z).toReal * (exam2425Green K hrow D z y).toReal)] at h
    rw [Matrix.mul_apply]
    simp only [L, G, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Matrix.neg_apply, Matrix.one_apply]
    have hxy : (x.val = y.val) ↔ x = y := Subtype.ext_iff.symm
    by_cases e : x = y
    · subst e; simp at h ⊢; linarith
    · have : ¬ (x.val = y.val) := fun h' => e (Subtype.ext h')
      simp only [this, ite_false] at h
      simp only [e, ite_false]
      linarith
  have h1 : (-L) * G = 1 := by rw [Matrix.neg_mul, hLG, neg_neg]
  have hinv : L⁻¹ = -G := Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, hLG, neg_neg])
  have hdet : IsUnit L.det :=
    Matrix.isUnit_det_of_right_inverse (B := -G) (by rw [Matrix.mul_neg, hLG, neg_neg])
  have h2 : G * (-L) = 1 := by
    have := Matrix.nonsing_inv_mul L hdet
    rw [hinv] at this
    rw [Matrix.mul_neg, ← Matrix.neg_mul]
    exact this
  exact ⟨hLG, h1, h2, (Matrix.isUnit_iff_isUnit_det L).mpr hdet, by rw [hinv, neg_neg]⟩

/-- Solution, question 3 (alternative): for `g : D → ℝ` and `x ∈ D̄`,
`(G_D g)(x) = ∑_{y∈D} E^x(∑_{k<τ} 1_{X_k=y}) g(y) = E^x(∑_{k<τ} g(X_k)) = -f(x)`
with `f` the solution with `h = 0`; `(G_D g)(x) = 0` on `∂D`; hence `L G_D g = -g`. -/
theorem source_exam2425_dirichlet_green_operator (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) (g : D → ℝ) :
    let Gg := fun x => ∑ y ∈ hD.toFinset, (exam2425Green K hrow D x y).toReal * sourceDirichletExtend D g y
    let f := exam2425ForcedSolution K hrow D 0 g
    (∀ x ∈ D ∪ sourceOuterBoundary K D,
      Gg x = ∑ y ∈ hD.toFinset, (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D
          (exam2425Indicator D y) ω ∂homogeneousMarkovPathMeasure K hrow x) * sourceDirichletExtend D g y ∧
      ∑ y ∈ hD.toFinset, (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D
          (exam2425Indicator D y) ω ∂homogeneousMarkovPathMeasure K hrow x) * sourceDirichletExtend D g y =
        ∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D g ω ∂homogeneousMarkovPathMeasure K hrow x ∧
      (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D g ω ∂homogeneousMarkovPathMeasure K hrow x) = -f x) ∧
    (∀ x ∈ sourceOuterBoundary K D, Gg x = 0) ∧
    (∀ x : D, (∑ z ∈ (hD.union hB).toFinset, (K x z).toReal * Gg z) - Gg x = -g x) := by
  intro Gg f
  obtain ⟨_, hfB, hfD⟩ := source_exam2425_dirichlet_forced_existence K hrow D hD hB hτ 0 g
  have h0 (ω : ℕ → E) : sourceDirichletExitPayoff (sourceOuterBoundary K D) (0 : sourceOuterBoundary K D → ℝ) ω = 0 := by
    simp [sourceDirichletExitPayoff, sourceDirichletExtend]
  have key : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      Gg x = ∑ y ∈ hD.toFinset, (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D
          (exam2425Indicator D y) ω ∂homogeneousMarkovPathMeasure K hrow x) * sourceDirichletExtend D g y ∧
      ∑ y ∈ hD.toFinset, (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D
          (exam2425Indicator D y) ω ∂homogeneousMarkovPathMeasure K hrow x) * sourceDirichletExtend D g y =
        ∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D g ω ∂homogeneousMarkovPathMeasure K hrow x ∧
      (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D g ω ∂homogeneousMarkovPathMeasure K hrow x) = -f x := by
    intro x hx
    refine ⟨Finset.sum_congr rfl fun y hy => ?_, ?_, ?_⟩
    · rw [(exam2425Green_eq K hrow D hD hB x (hτ x hx) y (hD.mem_toFinset.mp hy)).2.2]
    · have hi (y : E) : Integrable (fun ω => sourceDirichletExtend D g y *
          exam2425ForcingSum (sourceOuterBoundary K D) D (exam2425Indicator D y) ω)
          (homogeneousMarkovPathMeasure K hrow x) :=
        (exam2425_forcingSum_integrable _ _ D hB hD _ (hτ x hx)).const_mul _
      simp_rw [exam2425_forcingSum_decompose _ D hD g]
      rw [integral_finsetSum _ (fun y _ => hi y)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, mul_comm]
    · change _ = -∫ ω, exam2425ForcedPayoff (sourceOuterBoundary K D) D 0 g ω ∂homogeneousMarkovPathMeasure K hrow x
      simp only [exam2425ForcedPayoff, h0, zero_sub, integral_neg, neg_neg]
  have hGf : ∀ x ∈ D ∪ sourceOuterBoundary K D, Gg x = -f x := fun x hx => by
    obtain ⟨a, b, c⟩ := key x hx
    rw [a, b, c]
  refine ⟨key, fun x hx => ?_, fun x => ?_⟩
  · rw [hGf x (Or.inr hx)]
    have := hfB ⟨x, hx⟩
    change f x = 0 at this
    rw [this, neg_zero]
  · have h := hfD x
    change (∑ z ∈ (hD.union hB).toFinset, (K x z).toReal * f z) - f x = g x at h
    rw [Finset.sum_congr rfl (fun z hz => by rw [hGf z ((hD.union hB).mem_toFinset.mp hz)]),
      hGf x (Or.inl x.prop)]
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith

/-- The printed conclusion `G_D = L^{-1}` (solution, question 3) is FALSE: under
the exercise's hypotheses with `D ≠ ∅`, `G_D ≠ L^{-1}` (since `G_D = -L^{-1}` and
`L^{-1} ≠ 0`). -/
theorem source_exam2425_dirichlet_green_not_inverse (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite) (hDn : D.Nonempty)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) :
    letI : Fintype D := hD.fintype
    let L : Matrix D D ℝ := fun x y => (K x y).toReal - if x = y then 1 else 0
    let G : Matrix D D ℝ := fun x y => (exam2425Green K hrow D x y).toReal
    G ≠ L⁻¹ := by
  let : Fintype D := hD.fintype
  intro L G
  obtain ⟨hLG, -, -, -, hG⟩ := source_exam2425_dirichlet_green_inverse K hrow D hD hB hτ
  intro he
  obtain ⟨z, hz⟩ := hDn
  have h0 : G = 0 := by
    have : G = -G := by
      change G = -L⁻¹ at hG
      rw [← he] at hG
      exact hG
    have h2 : (2 : ℝ) • G = 0 := by rw [two_smul]; nth_rewrite 2 [this]; exact add_neg_cancel G
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  change L * G = -1 at hLG
  have := congrFun (congrFun hLG ⟨z, hz⟩) ⟨z, hz⟩
  rw [h0, Matrix.mul_zero] at this
  simp at this

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- `𝓕`: real functions on `D̄ = D ∪ ∂D` vanishing on `∂D`. -/
def exam2425F (K : E → E → ℝ≥0∞) (D : Set E) :
    Submodule ℝ (↥(D ∪ sourceOuterBoundary K D) → ℝ) where
  carrier := {φ | ∀ a : ↥(D ∪ sourceOuterBoundary K D), a.val ∈ sourceOuterBoundary K D → φ a = 0}
  add_mem' := by
    intro φ ψ hφ hψ a ha
    simp [hφ a ha, hψ a ha]
  zero_mem' := by intro a _; rfl
  smul_mem' := by
    intro c φ hφ a ha
    simp [hφ a ha]

/-- Restriction to `D`, with inverse the extension by zero on `∂D`. -/
def exam2425FEquiv (K : E → E → ℝ≥0∞) (D : Set E) : exam2425F K D ≃ₗ[ℝ] (D → ℝ) where
  toFun φ x := φ.1 ⟨x, Or.inl x.prop⟩
  invFun v := ⟨fun a => if h : a.val ∈ D then v ⟨a.val, h⟩ else 0, by
    intro a ha
    have : a.val ∉ D := ha.1
    simp [this]⟩
  left_inv φ := by
    apply Subtype.ext
    funext a
    by_cases h : a.val ∈ D
    · simp [h]
    · have hB : a.val ∈ sourceOuterBoundary K D := a.prop.resolve_left h
      simp only [h, dite_false]
      exact (φ.2 a hB).symm
  right_inv v := by
    funext x
    simp [x.prop]
  map_add' φ ψ := rfl
  map_smul' c φ := rfl

/-- Question 3 / solution: `𝓕 ≅ ℝ^D ≅ ℝ^{|D|}`; the canonical basis of `ℝ^D`
corresponds to the indicators `1_y`, `y ∈ D`. -/
theorem source_exam2425_dirichlet_F_identification (K : E → E → ℝ≥0∞) (D : Set E)
    (hD : D.Finite) :
    letI : Fintype D := hD.fintype
    (∀ (φ : exam2425F K D) (x : D), exam2425FEquiv K D φ x = φ.1 ⟨x, Or.inl x.prop⟩) ∧
    (∀ y : D, ((exam2425FEquiv K D).symm (Pi.single y 1)).1 =
      fun a => if a.val = y.val then 1 else 0) ∧
    (∃ b : Module.Basis D ℝ (exam2425F K D), ∀ y : D,
      (b y).1 = fun a => if a.val = y.val then 1 else 0) ∧
    Module.finrank ℝ (exam2425F K D) = Fintype.card D ∧
    Nonempty ((D → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card D) → ℝ)) := by
  let : Fintype D := hD.fintype
  have hsingle : ∀ y : D, ((exam2425FEquiv K D).symm (Pi.single y 1)).1 =
      fun a => if a.val = y.val then 1 else 0 := by
    intro y
    funext a
    change (if h : a.val ∈ D then (Pi.single y (1:ℝ) : D → ℝ) ⟨a.val, h⟩ else 0) = _
    by_cases h : a.val ∈ D
    · simp only [h, dite_true]
      by_cases e : a.val = y.val
      · have : (⟨a.val, h⟩ : D) = y := Subtype.ext e
        simp [e]
      · have : (⟨a.val, h⟩ : D) ≠ y := fun h' => e (congrArg Subtype.val h')
        simp [this, e]
    · have e : a.val ≠ y.val := fun e => h (e ▸ y.prop)
      simp [h, e]
  refine ⟨fun φ x => rfl, hsingle, ⟨(Pi.basisFun ℝ D).map (exam2425FEquiv K D).symm, fun y => ?_⟩, ?_,
    ⟨LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin D).symm⟩⟩
  · simp only [Module.Basis.map_apply, Pi.basisFun_apply]
    exact hsingle y
  · rw [(exam2425FEquiv K D).finrank_eq, Module.finrank_fintype_fun_eq_card]

end ProSto.Markov
