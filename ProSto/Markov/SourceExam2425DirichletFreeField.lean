import ProSto.Markov.SourceExam2425DirichletGreen
import ProSto.Markov.KolmogorovSourceWeightCriterion
import ProSto.Markov.SourceLatticeWalkInvariantFacts
import ProSto.Gaussian.GaussianDensityCanonical

/-! Examen ProSto 2024–2025, exercice 2, questions 4–7 and their solution:
Dirichlet energy for a reversible measure, the associated inner product on `𝓕`,
the discrete Gaussian free field covariance `G_D(x,y)/μ(y)`, and the
nearest-neighbour form on `ℤ^d`. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Generator entries `L(x,y) = P(x,y) - 1_{x=y}` as reals. -/
def exam2425Gen (K : E → E → ℝ≥0∞) (x y : E) : ℝ := (K x y).toReal - if x = y then 1 else 0

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- For `x ∈ D`, the row of `P` sums to one on the finite closure `D̄`. -/
theorem exam2425_row_sum_closure (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (hD : D.Finite) (hB : (sourceOuterBoundary K D).Finite) (x : E) (hx : x ∈ D) :
    ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal = 1 := by
  have h : (∑' y, K x y) = ∑ y ∈ (hD.union hB).toFinset, K x y :=
    tsum_eq_sum (fun y hy => sourceOuterBoundary_row_support K D x hx y (by simpa using hy))
  rw [← ENNReal.toReal_sum (fun y _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum y).trans_eq (hrow x))), ← h, hrow x, ENNReal.toReal_one]

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- Real detailed balance from the source `ℝ≥0∞` detailed balance. -/
theorem exam2425_real_detailed_balance (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞)
    (hdb : SourceDetailedBalance μ K) (x y : E) :
    (μ x).toReal * (K x y).toReal = (μ y).toReal * (K y x).toReal := by
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hdb x y]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Question 4 (and its solution): for a reversible `μ` (finite weights) and
`φ` vanishing on `∂D`, with sums over `x, y ∈ D̄`,
`-∑ μ(x) L(x,y) φ(x) φ(y) = ½ ∑ μ(x) P(x,y) (φ(x) - φ(y))²`. -/
theorem source_exam2425_dirichlet_energy_identity (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (μ : E → ℝ≥0∞) (hdb : SourceDetailedBalance μ K)
    (φ : E → ℝ) (hφ : ∀ y ∈ sourceOuterBoundary K D, φ y = 0) :
    -(∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * exam2425Gen K x y * φ x * φ y) =
      (1/2 : ℝ) * ∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * (K x y).toReal * (φ x - φ y)^2 := by
  set s := (hD.union hB).toFinset
  let m := fun x => (μ x).toReal
  have hrs : ∀ x ∈ s, m x * φ x ^ 2 * ∑ y ∈ s, (K x y).toReal = m x * φ x ^ 2 := by
    intro x hx
    rcases (hD.union hB).mem_toFinset.mp hx with hxD | hxB
    · rw [exam2425_row_sum_closure K hrow D hD hB x hxD, mul_one]
    · simp [hφ x hxB]
  have T1 : (∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * φ x ^ 2) = ∑ x ∈ s, m x * φ x ^ 2 := by
    rw [← Finset.sum_congr rfl hrs]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have T3 : (∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * φ y ^ 2) = ∑ x ∈ s, m x * φ x ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_congr rfl hrs]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := exam2425_real_detailed_balance K μ hdb x y
    simp only [m] at this ⊢
    rw [this]; ring
  have hL : (∑ x ∈ s, ∑ y ∈ s, m x * exam2425Gen K x y * φ x * φ y) =
      (∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * φ x * φ y) - ∑ x ∈ s, m x * φ x ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [exam2425Gen, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, hx, ite_true]
    ring
  have hR : (∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * (φ x - φ y)^2) =
      (∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * φ x ^ 2) -
        2 * (∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * φ x * φ y) +
        (∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * φ y ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  change -(∑ x ∈ s, ∑ y ∈ s, m x * exam2425Gen K x y * φ x * φ y) =
    (1/2 : ℝ) * ∑ x ∈ s, ∑ y ∈ s, m x * (K x y).toReal * (φ x - φ y)^2
  rw [hL, hR, T1, T3]
  ring

/-- The bilinear form `(φ₁, φ₂) ↦ -∑_{x,y ∈ D̄} μ(x) L(x,y) φ₁(x) φ₂(y)`. -/
def exam2425Energy (K : E → E → ℝ≥0∞) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (μ : E → ℝ≥0∞) (φ₁ φ₂ : E → ℝ) : ℝ :=
  -∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
    (μ x).toReal * exam2425Gen K x y * φ₁ x * φ₂ y

/-- Zero-energy propagation: a set closed under positive transitions contains
every state reachable from its points. -/
theorem exam2425_closed_reach (K : E → E → ℝ≥0∞) (C : Set E)
    (hC : ∀ z ∈ C, ∀ w, 0 < K z w → w ∈ C) (x : E) (hx : x ∈ C) :
    ∀ n w, 0 < countableKernelPower K n x w → w ∈ C := by
  intro n
  induction n with
  | zero =>
    intro w hw
    simp only [countableKernelPower] at hw
    split_ifs at hw with h
    · exact h ▸ hx
    · exact (lt_irrefl _ hw).elim
  | succ n ih =>
    intro w hw
    change 0 < ∑' z, countableKernelPower K n x z * K z w at hw
    obtain ⟨z, hz⟩ : ∃ z, countableKernelPower K n x z * K z w ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hw
    have h1 : 0 < countableKernelPower K n x z := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hz)
    have h2 : 0 < K z w := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hz)
    exact hC z (ih z h1) w h2

/-- Question 5 and its solution: for an irreducible chain with reversible
measure `μ`, the form `⟨-Lφ₁, φ₂⟩_μ` is bilinear, symmetric, nonnegative and
definite on `𝓕` (functions on `D̄` vanishing on `∂D`): an inner product. -/
theorem source_exam2425_dirichlet_inner_product (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (hBn : (sourceOuterBoundary K D).Nonempty)
    (μ : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) (hirr : SourceCycleIrreducible K) :
    let ip := exam2425Energy K D hD hB μ
    (∀ φ₁ φ₂, ip φ₁ φ₂ = ∑ x ∈ (hD.union hB).toFinset, (μ x).toReal *
        (-∑ y ∈ (hD.union hB).toFinset, exam2425Gen K x y * φ₁ y) * φ₂ x) ∧
    (∀ φ₁ φ₂, ip φ₁ φ₂ = ip φ₂ φ₁) ∧
    (∀ (a : ℝ) φ₁ φ₁' φ₂, ip (fun x => a * φ₁ x + φ₁' x) φ₂ = a * ip φ₁ φ₂ + ip φ₁' φ₂) ∧
    (∀ x, 0 < (μ x).toReal) ∧
    (∀ φ, (∀ y ∈ sourceOuterBoundary K D, φ y = 0) → 0 ≤ ip φ φ) ∧
    (∀ φ, (∀ y ∈ sourceOuterBoundary K D, φ y = 0) → ip φ φ = 0 →
      (∀ x ∈ D ∪ sourceOuterBoundary K D, ∀ y ∈ D ∪ sourceOuterBoundary K D, 0 < K x y → φ x = φ y) ∧
      ∀ x ∈ D ∪ sourceOuterBoundary K D, φ x = 0) := by
  intro ip
  set s := (hD.union hB).toFinset
  have hpos : ∀ x, 0 < (μ x).toReal := fun x =>
    ENNReal.toReal_pos (sourceReversibleWeight_pos K hrow hirr μ hμ x).ne' (hμ.1 x)
  have hsymL : ∀ x y, (μ x).toReal * exam2425Gen K x y = (μ y).toReal * exam2425Gen K y x := by
    intro x y
    have := exam2425_real_detailed_balance K μ hμ.2.2 x y
    by_cases e : x = y
    · subst e; rfl
    · simp only [exam2425Gen, e, Ne.symm e, ite_false, sub_zero]
      exact this
  have hsym : ∀ φ₁ φ₂, ip φ₁ φ₂ = ip φ₂ φ₁ := by
    intro φ₁ φ₂
    simp only [ip, exam2425Energy]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hsymL x y]; ring
  have henergy : ∀ φ, (∀ y ∈ sourceOuterBoundary K D, φ y = 0) →
      ip φ φ = (1/2 : ℝ) * ∑ x ∈ s, ∑ y ∈ s, (μ x).toReal * (K x y).toReal * (φ x - φ y)^2 :=
    fun φ hφ => source_exam2425_dirichlet_energy_identity K hrow D hD hB μ hμ.2.2 φ hφ
  have hnn : ∀ φ : E → ℝ, ∀ x y, 0 ≤ (μ x).toReal * (K x y).toReal * (φ x - φ y)^2 := fun φ x y =>
    mul_nonneg (mul_nonneg (hpos x).le ENNReal.toReal_nonneg) (sq_nonneg _)
  refine ⟨fun φ₁ φ₂ => ?_, hsym, fun a φ₁ φ₁' φ₂ => ?_, hpos, fun φ hφ => ?_, fun φ hφ h0 => ?_⟩
  · rw [hsym]
    simp only [ip, exam2425Energy, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · have e : ∀ x y, (μ x).toReal * exam2425Gen K x y * (a * φ₁ x + φ₁' x) * φ₂ y =
        a * ((μ x).toReal * exam2425Gen K x y * φ₁ x * φ₂ y) +
          (μ x).toReal * exam2425Gen K x y * φ₁' x * φ₂ y := fun x y => by ring
    simp only [ip, exam2425Energy, e, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · rw [henergy φ hφ]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hnn φ x y)
  · rw [henergy φ hφ] at h0
    have hsum : ∑ x ∈ s, ∑ y ∈ s, (μ x).toReal * (K x y).toReal * (φ x - φ y)^2 = 0 := by linarith
    have hedge : ∀ x ∈ D ∪ sourceOuterBoundary K D, ∀ y ∈ D ∪ sourceOuterBoundary K D,
        0 < K x y → φ x = φ y := by
      intro x hx y hy hK
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => hnn φ x y)).mp
        hsum x ((hD.union hB).mem_toFinset.mpr hx)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn φ x y)).mp h1 y
        ((hD.union hB).mem_toFinset.mpr hy)
      have hKr : 0 < (K x y).toReal := ENNReal.toReal_pos hK.ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans_eq (hrow x)))
      have := (mul_eq_zero.mp h2).resolve_left (mul_pos (hpos x) hKr).ne'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    refine ⟨hedge, fun x hx => ?_⟩
    rcases hx with hxD | hxB
    · by_contra hne
      let C : Set E := {z | z ∈ D ∧ φ z = φ x}
      have hC : ∀ z ∈ C, ∀ w, 0 < K z w → w ∈ C := by
        intro z hz w hw
        have hwA : w ∈ D ∪ sourceOuterBoundary K D := by
          by_contra hn
          exact (lt_irrefl _ ((sourceOuterBoundary_row_support K D z hz.1 w hn) ▸ hw))
        have hφw : φ w = φ x := (hedge z (Or.inl hz.1) w hwA hw).symm.trans hz.2
        refine ⟨?_, hφw⟩
        rcases hwA with h | h
        · exact h
        · exact (hne (hφw.symm.trans (hφ w h))).elim
      obtain ⟨b, hb⟩ := hBn
      obtain ⟨n, -, hn⟩ := hirr.2 x b
      exact hb.1 (exam2425_closed_reach K C hC x ⟨hxD, rfl⟩ n b hn).1
    · exact hφ x hxB

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- A sum over `D̄` of a function vanishing on `∂D`, through an enumeration of `D`. -/
theorem exam2425_sum_closure_enum (K : E → E → ℝ≥0∞) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) {n : ℕ} (e : Fin n ≃ D) (F : E → ℝ)
    (hF : ∀ y ∈ sourceOuterBoundary K D, F y = 0) :
    ∑ x ∈ (hD.union hB).toFinset, F x = ∑ i, F (e i) := by
  let : Fintype D := hD.fintype
  have h1 : ∑ x ∈ (hD.union hB).toFinset, F x = ∑ x ∈ hD.toFinset, F x := by
    symm
    apply Finset.sum_subset
    · intro y hy; simp only [Set.Finite.mem_toFinset] at hy ⊢; exact Or.inl hy
    · intro y hy hyD
      simp only [Set.Finite.mem_toFinset] at hy hyD
      exact hF y (hy.resolve_left hyD)
  rw [h1, Finset.sum_subtype hD.toFinset (fun z => hD.mem_toFinset) F]
  exact (Equiv.sum_comp e (fun z : D => F z)).symm

/-- The energy of `φ ∈ 𝓕` written in an enumeration `e : Fin n ≃ D`
(the identification `𝓕 ≅ ℝ^{|D|}`, numérotation arbitraire). -/
theorem exam2425_energy_enum (K : E → E → ℝ≥0∞) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (μ : E → ℝ≥0∞) {n : ℕ} (e : Fin n ≃ D)
    (φ₁ φ₂ : E → ℝ) (h₁ : ∀ y ∈ sourceOuterBoundary K D, φ₁ y = 0)
    (h₂ : ∀ y ∈ sourceOuterBoundary K D, φ₂ y = 0) :
    exam2425Energy K D hD hB μ φ₁ φ₂ =
      ∑ i, ∑ j, (μ (e i)).toReal * (-exam2425Gen K (e i) (e j)) * φ₁ (e i) * φ₂ (e j) := by
  unfold exam2425Energy
  rw [exam2425_sum_closure_enum K D hD hB e _ (fun y hy => by simp [h₁ y hy])]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exam2425_sum_closure_enum K D hD hB e _ (fun y hy => by simp [h₂ y hy]),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Matrix facts behind question 6: with `M = -diag(μ) L` and
`Γ(x,y) = G_D(x,y)/μ(y)` (in an enumeration of `D`), `M Γ = 1`, `M` is
symmetric positive semidefinite, hence `Γ = M⁻¹` is positive semidefinite and
invertible with `Γ⁻¹ = M`. -/
theorem exam2425_free_field_matrices (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (hBn : (sourceOuterBoundary K D).Nonempty)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (μ : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) (hirr : SourceCycleIrreducible K)
    {n : ℕ} (e : Fin n ≃ D) :
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j => (μ (e i)).toReal * (-exam2425Gen K (e i) (e j))
    let Γ : Matrix (Fin n) (Fin n) ℝ := fun i j => (exam2425Green K hrow D (e i) (e j)).toReal /
      (μ (e j)).toReal
    M * Γ = 1 ∧ M.PosSemidef ∧ Γ.PosSemidef ∧ IsUnit Γ ∧ Γ⁻¹ = M := by
  intro M Γ
  let : Fintype D := hD.fintype
  obtain ⟨-, -, -, hpos, hnn, -⟩ :=
    source_exam2425_dirichlet_inner_product K hrow D hD hB hBn μ hμ hirr
  obtain ⟨hLG, -⟩ := source_exam2425_dirichlet_green_inverse K hrow D hD hB hτ
  have hLG' : ∀ i k, ∑ j, exam2425Gen K (e i) (e j) * (exam2425Green K hrow D (e j) (e k)).toReal =
      -(if i = k then 1 else 0) := by
    intro i k
    have h0 := congrFun (congrFun hLG (e i)) (e k)
    have h : ∑ z : D, ((K (e i) z).toReal - if e i = z then 1 else 0) *
        (exam2425Green K hrow D z (e k)).toReal = (-1 : Matrix D D ℝ) (e i) (e k) := h0
    rw [Matrix.neg_apply, Matrix.one_apply] at h
    rw [← Equiv.sum_comp e] at h
    have hik : (e i = e k) ↔ i = k := e.injective.eq_iff
    simp only [hik] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [exam2425Gen, Subtype.ext_iff]
  have hMG : M * Γ = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ j, M i j * Γ j k = (μ (e i)).toReal / (μ (e k)).toReal *
        -(∑ j, exam2425Gen K (e i) (e j) * (exam2425Green K hrow D (e j) (e k)).toReal) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M, Γ]
      ring
    rw [this, hLG' i k]
    by_cases hik : i = k
    · subst hik; simp [(hpos _).ne']
    · simp [hik]
  have hsymL : ∀ x y, (μ x).toReal * exam2425Gen K x y = (μ y).toReal * exam2425Gen K y x := by
    intro x y
    have := exam2425_real_detailed_balance K μ hμ.2.2 x y
    by_cases h : x = y
    · subst h; rfl
    · simp only [exam2425Gen, h, Ne.symm h, ite_false, sub_zero]
      exact this
  have hMpsd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
    · simp only [star_trivial, M]
      have := hsymL (e j) (e i)
      linarith
    · let φ : E → ℝ := fun y => if h : y ∈ D then x (e.symm ⟨y, h⟩) else 0
      have hφB : ∀ y ∈ sourceOuterBoundary K D, φ y = 0 := fun y hy => by
        simp [φ, hy.1]
      have hφe : ∀ i, φ (e i) = x i := fun i => by simp [φ]
      have h0 := hnn φ hφB
      rw [exam2425_energy_enum K D hD hB μ e φ φ hφB hφB] at h0
      simp only [hφe] at h0
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      convert h0 using 2 with i _ j _
      simp only [M]; ring_nf
  have hinv : M⁻¹ = Γ := Matrix.inv_eq_right_inv hMG
  have hdetM : IsUnit M.det := Matrix.isUnit_det_of_right_inverse hMG
  have hGM : Γ * M = 1 := by rw [← hinv]; exact Matrix.nonsing_inv_mul M hdetM
  refine ⟨hMG, hMpsd, hinv ▸ hMpsd.inv, (Matrix.isUnit_iff_isUnit_det Γ).mpr
    (Matrix.isUnit_det_of_right_inverse hGM), Matrix.inv_eq_right_inv hGM⟩

/-- Solution of question 6, matrix part: `μ(x)L(x,y) = (diag(μ) L)(x,y)`; the
covariance `(-diag(μ) L)⁻¹` equals `G_D diag(μ)⁻¹`, i.e. `G_D(x,y)/μ(y)`. -/
theorem source_exam2425_dirichlet_free_field_matrices (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (hBn : (sourceOuterBoundary K D).Nonempty)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (μ : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) (hirr : SourceCycleIrreducible K)
    {n : ℕ} (e : Fin n ≃ D) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun i j => exam2425Gen K (e i) (e j)
    let Dμ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (μ (e i)).toReal
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => (exam2425Green K hrow D (e i) (e j)).toReal
    (∀ i j, (Dμ * L) i j = (μ (e i)).toReal * L i j) ∧
    (-(Dμ * L))⁻¹ = G * Dμ⁻¹ ∧
    (∀ i j, (G * Dμ⁻¹) i j = G i j / (μ (e j)).toReal) ∧
    (-(Dμ * L)).PosSemidef ∧ (G * Dμ⁻¹).PosSemidef := by
  intro L Dμ G
  obtain ⟨hMG, hMpsd, hΓpsd, -, -⟩ := exam2425_free_field_matrices K hrow D hD hB hBn hτ μ hμ hirr e
  have hDL : ∀ i j, (Dμ * L) i j = (μ (e i)).toReal * L i j := fun i j => by
    simp [Dμ, Matrix.diagonal_mul]
  obtain ⟨-, -, -, hpos, -, -⟩ :=
    source_exam2425_dirichlet_inner_product K hrow D hD hB hBn μ hμ hirr
  have hu : IsUnit (fun i => (μ (e i)).toReal) :=
    Pi.isUnit_iff.mpr fun i => (hpos _).ne'.isUnit
  have hGD : ∀ i j, (G * Dμ⁻¹) i j = G i j / (μ (e j)).toReal := fun i j => by
    simp only [Dμ, Matrix.inv_diagonal, Matrix.mul_diagonal, div_eq_mul_inv]
    congr 1
    have h1 := congrFun (Ring.mul_inverse_cancel _ hu) j
    simp only [Pi.mul_apply, Pi.one_apply] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hM : -(Dμ * L) = fun i j => (μ (e i)).toReal * (-exam2425Gen K (e i) (e j)) := by
    ext i j; rw [Matrix.neg_apply, hDL]; simp [L]
  have hΓ : G * Dμ⁻¹ = fun i j => (exam2425Green K hrow D (e i) (e j)).toReal / (μ (e j)).toReal := by
    ext i j; rw [hGD]
  refine ⟨hDL, ?_, hGD, hM ▸ hMpsd, hΓ ▸ hΓpsd⟩
  rw [hM, hΓ]
  exact Matrix.inv_eq_right_inv hMG

/-- Question 6 and its solution: the Gaussian law `𝓖` on `𝓕 ≅ ℝ^{|D|}` with density
proportional to `exp(-½⟨-Lφ,φ⟩_μ)` exists, is unique (every normalisation
constant making it a probability is the same), is the centred Gaussian with
covariance `Γ = (-diag(μ) L)⁻¹`, and `Cov(x,y) = G_D(x,y)/μ(y)`. -/
theorem source_exam2425_dirichlet_free_field_covariance (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (hBn : (sourceOuterBoundary K D).Nonempty)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (μ : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) (hirr : SourceCycleIrreducible K)
    {n : ℕ} (e : Fin n ≃ D) :
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
      ∑ i, ∑ j, (μ (e i)).toReal * (-exam2425Gen K (e i) (e j)) * z i * z j
    let W : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-(1/2) * q z)))
    let Γ : Matrix (Fin n) (Fin n) ℝ := fun i j => (exam2425Green K hrow D (e i) (e j)).toReal /
      (μ (e j)).toReal
    (∀ φ : E → ℝ, (∀ y ∈ sourceOuterBoundary K D, φ y = 0) →
      q (WithLp.toLp 2 (fun i => φ (e i))) = exam2425Energy K D hD hB μ φ φ) ∧
    (∃ c : ℝ≥0∞, IsProbabilityMeasure (c • W)) ∧
    ∀ c : ℝ≥0∞, IsProbabilityMeasure (c • W) →
      c • W = multivariateGaussian 0 Γ ∧
      ∀ i j, cov[fun z => z i, fun z => z j; c • W] =
        (exam2425Green K hrow D (e i) (e j)).toReal / (μ (e j)).toReal := by
  intro q W Γ
  obtain ⟨hMG, hMpsd, hΓpsd, hΓunit, hΓinv⟩ :=
    exam2425_free_field_matrices K hrow D hD hB hBn hτ μ hμ hirr e
  set M : Matrix (Fin n) (Fin n) ℝ := fun i j => (μ (e i)).toReal * (-exam2425Gen K (e i) (e j)) with hM
  have hq : ∀ z : EuclideanSpace ℝ (Fin n),
      q z = dotProduct (WithLp.ofLp z) (Matrix.mulVec M (WithLp.ofLp z)) := by
    intro z
    simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum, M]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring_nf
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-(1/2) * q z))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.measurable_exp.comp
    apply Measurable.const_mul
    apply Finset.measurable_sum; intro i _
    apply Finset.measurable_sum; intro j _
    exact ((measurable_const.mul (measurable_pi_apply i |>.comp (WithLp.measurable_ofLp 2 _))).mul
      (measurable_pi_apply j |>.comp (WithLp.measurable_ofLp 2 _)))
  set S := Real.sqrt ((2 * Real.pi) ^ n * Γ.det)
  have hgauss : multivariateGaussian 0 Γ = ENNReal.ofReal S⁻¹ • W := by
    rw [ProSto.Gaussian.multivariateGaussian_source_density 0 Γ hΓpsd hΓunit, hΓinv, ← withDensity_smul _ hmeas]
    congr 1
    funext x
    simp only [sub_zero, Pi.smul_apply, smul_eq_mul]
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM, ← hq, div_eq_mul_inv, mul_comm,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    congr 2
    ring_nf
  have hprob : IsProbabilityMeasure (ENNReal.ofReal S⁻¹ • W) := hgauss ▸ inferInstance
  have hc0 : ENNReal.ofReal S⁻¹ * W Set.univ = 1 := by
    have := hprob.measure_univ
    rw [Measure.smul_apply, smul_eq_mul] at this
    exact this
  have hW0 : W Set.univ ≠ 0 := fun h => by rw [h, mul_zero] at hc0; exact zero_ne_one hc0
  have hWt : W Set.univ ≠ ⊤ := fun h => by
    rw [h] at hc0
    by_cases h0 : ENNReal.ofReal S⁻¹ = 0
    · rw [h0, zero_mul] at hc0; exact zero_ne_one hc0
    · rw [ENNReal.mul_top h0] at hc0; exact ENNReal.top_ne_one hc0
  refine ⟨fun φ hφ => ?_, ⟨_, hprob⟩, fun c hc => ?_⟩
  · rw [exam2425_energy_enum K D hD hB μ e φ φ hφ hφ]
  · have hc1 : c * W Set.univ = 1 := by
      have := hc.measure_univ
      rw [Measure.smul_apply, smul_eq_mul] at this
      exact this
    have hcc : c = ENNReal.ofReal S⁻¹ :=
      (ENNReal.mul_left_inj hW0 hWt).mp (hc1.trans hc0.symm)
    have hν : c • W = multivariateGaussian 0 Γ := by rw [hgauss, hcc]
    refine ⟨hν, fun i j => ?_⟩
    rw [hν, covariance_eval_multivariateGaussian hΓpsd i j]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Solution of question 4, the displayed steps: `P(x,y) = L(x,y)` for `x ≠ y`,
so the `P`-energy equals the `L`-energy; `∑_{y∈D̄} L(x,y) = 0` for `x ∈ D`; and the
whole equals `2⟨-Lφ,φ⟩_μ`. -/
theorem source_exam2425_dirichlet_energy_solution_steps (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (μ : E → ℝ≥0∞) (hdb : SourceDetailedBalance μ K)
    (φ : E → ℝ) (hφ : ∀ y ∈ sourceOuterBoundary K D, φ y = 0) :
    (∀ x y, x ≠ y → exam2425Gen K x y = (K x y).toReal) ∧
    (∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * (K x y).toReal * (φ x - φ y)^2) =
      ∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * exam2425Gen K x y * (φ x - φ y)^2 ∧
    (∀ x ∈ D, ∑ y ∈ (hD.union hB).toFinset, exam2425Gen K x y = 0) ∧
    (∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * (K x y).toReal * (φ x - φ y)^2) = 2 * exam2425Energy K D hD hB μ φ φ := by
  refine ⟨fun x y h => by simp [exam2425Gen, h], ?_, fun x hx => ?_, ?_⟩
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · subst h; simp
    · simp [exam2425Gen, h]
  · have hx' : x ∈ (hD.union hB).toFinset := (hD.union hB).mem_toFinset.mpr (Or.inl hx)
    simp only [exam2425Gen, Finset.sum_sub_distrib, Finset.sum_ite_eq, hx', ite_true,
      exam2425_row_sum_closure K hrow D hD hB x hx, sub_self]
  · have := source_exam2425_dirichlet_energy_identity K hrow D hD hB μ hdb φ hφ
    unfold exam2425Energy
    linarith

/-- The simple random walk on `ℤ^d` (kernel `latticeWalkStepKernel`). -/
def exam2425LatticeKernel (d : ℕ) (hd : 0 < d) (x y : Fin d → ℤ) : ℝ≥0∞ :=
  latticeWalkStepKernel d hd x {y}

theorem exam2425LatticeKernel_row (d : ℕ) (hd : 0 < d) (x : Fin d → ℤ) :
    ∑' y, exam2425LatticeKernel d hd x y = 1 :=
  probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
    ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)

/-- Question 7 and its solution: for the simple random walk on `ℤ^d`, `d ≥ 1`,
`L(x,y) = (2d)⁻¹ 1_{x∼y} - 1_{x=y}`, the chain is irreducible and every positive
finite multiple `α` of counting measure is reversible, and for `φ ∈ 𝓕`
`½⟨-Lφ,φ⟩_μ = (α/(8d)) ∑_{(x,y), x∼y} (φ(x)-φ(y))² = (α/(4d)) ∑_{edges {x,y}} (φ(x)-φ(y))²`;
hence the density is `exp(-β ∑_{x∼y}(φ(x)-φ(y))²)` with `β = α/(4d) > 0` when the sum runs over
edges (each unordered pair once; this is the value printed in the solution) and
`β = α/(8d)` when it runs over ordered pairs. All sums are over `D̄`; pairs outside
`D̄` contribute nothing since `φ = 0` off `D`. -/
theorem source_exam2425_dirichlet_lattice_density (d : ℕ) (hd : 0 < d)
    (D : Set (Fin d → ℤ)) (hD : D.Finite)
    (hB : (sourceOuterBoundary (exam2425LatticeKernel d hd) D).Finite)
    (α : ℝ≥0∞) (hα0 : α ≠ 0) (hαt : α ≠ ⊤)
    (φ : (Fin d → ℤ) → ℝ) (hφ : ∀ y ∈ sourceOuterBoundary (exam2425LatticeKernel d hd) D, φ y = 0) :
    let K := exam2425LatticeKernel d hd
    let s := (hD.union hB).toFinset
    let adj := fun x y : Fin d → ℤ => ∑ i, (x i - y i).natAbs = 1
    let ordered := ∑ x ∈ s, ∑ y ∈ s, if adj x y then (φ x - φ y)^2 else 0
    let edges := ∑ x ∈ s, ∑ y ∈ s, if adj x y ∧ toLex x < toLex y then (φ x - φ y)^2 else 0
    (∀ x y, exam2425Gen K x y = (if adj x y then (2 * d : ℝ)⁻¹ else 0) - if x = y then 1 else 0) ∧
    SourceCycleIrreducible K ∧ SourceReversibleWeight K (fun _ => α) ∧
    (1/2 : ℝ) * exam2425Energy K D hD hB (fun _ => α) φ φ = α.toReal / (8 * d) * ordered ∧
    ordered = 2 * edges ∧
    0 < α.toReal / (4 * d) ∧
    Real.exp (-(1/2) * exam2425Energy K D hD hB (fun _ => α) φ φ) =
      Real.exp (-(α.toReal / (4 * d)) * edges) ∧
    Real.exp (-(1/2) * exam2425Energy K D hD hB (fun _ => α) φ φ) =
      Real.exp (-(α.toReal / (8 * d)) * ordered) := by
  intro K s adj ordered edges
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hKr : ∀ x y, (K x y).toReal = if adj x y then (2 * d : ℝ)⁻¹ else 0 := by
    intro x y
    simp only [K, exam2425LatticeKernel, latticeWalkStepKernel_atom, adj]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_mul]; simp
    · simp
  have hsym : ∀ x y, K x y = K y x := latticeWalk_symmetric d hd
  have hadj : ∀ x y, adj x y ↔ adj y x := by
    intro x y
    simp only [adj]
    have : ∀ i, (x i - y i).natAbs = (y i - x i).natAbs := fun i => by
      rw [← neg_sub (y i) (x i), Int.natAbs_neg]
    simp only [this]
  have hdb : SourceDetailedBalance (fun _ => α) K := fun x y => by simp only [hsym x y]
  have hirr : SourceCycleIrreducible K := ⟨⟨0⟩, (latticeWalk_irreducible_reversible_no_law d hd).1⟩
  have hrev : SourceReversibleWeight K (fun _ => α) :=
    ⟨fun _ => hαt, ⟨0, pos_iff_ne_zero.mpr hα0⟩, hdb⟩
  have hE := source_exam2425_dirichlet_energy_identity K (exam2425LatticeKernel_row d hd) D hD hB
    (fun _ => α) hdb φ hφ
  have hhalf : (1/2 : ℝ) * exam2425Energy K D hD hB (fun _ => α) φ φ = α.toReal / (8 * d) * ordered := by
    unfold exam2425Energy
    rw [hE]
    simp only [ordered, hKr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · field_simp; ring
    · simp
  have hord : ordered = 2 * edges := by
    have hsplit : ordered = edges + ∑ x ∈ s, ∑ y ∈ s,
        if adj x y ∧ toLex y < toLex x then (φ x - φ y)^2 else 0 := by
      simp only [ordered, edges, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases ha : adj x y
      · have hne : x ≠ y := by
          rintro rfl; simp [adj] at ha
        rcases lt_trichotomy (toLex x) (toLex y) with h1 | h1 | h1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, h1⟩), ite_eq_right_of_eq_false _ _ (eq_false (fun h => not_lt.mpr h1.le h.2)), add_zero]
        · exact absurd (toLex.injective h1) hne
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_right_of_eq_false _ _ (eq_false (fun h => not_lt.mpr h1.le h.2)), ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, h1⟩), zero_add]
      · simp [ha]
    rw [hsplit, two_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : adj x y ∧ toLex x < toLex y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨(hadj x y).mp h.1, h.2⟩)]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ⟨(hadj y x).mp h'.1, h'.2⟩))]
  have hβ : 0 < α.toReal / (4 * d) :=
    div_pos (ENNReal.toReal_pos hα0 hαt) (by positivity)
  refine ⟨fun x y => by rw [exam2425Gen, hKr]; congr 1; split_ifs <;> rfl, hirr, hrev, hhalf, hord, hβ, ?_, ?_⟩
  · congr 1
    have : -(1/2 : ℝ) * exam2425Energy K D hD hB (fun _ => α) φ φ =
        -((1/2 : ℝ) * exam2425Energy K D hD hB (fun _ => α) φ φ) := by ring
    rw [this, hhalf, hord]
    field_simp; ring
  · congr 1
    have : -(1/2 : ℝ) * exam2425Energy K D hD hB (fun _ => α) φ φ =
        -((1/2 : ℝ) * exam2425Energy K D hD hB (fun _ => α) φ φ) := by ring
    rw [this, hhalf]
    ring

end ProSto.Markov
