import ProSto.Markov.SourceExam2425DirichletFreeField
import ProSto.Martingales.SourceExam2425ReinforcementLinear
import ProSto.Markov.SourcePolyaUrnMarkov

/-!
# Examen 2024–2025: two census items

Source: `examen-prosto-2024-2025.tex` (v2).

1. Solution of exercise 2, question 4, lines 652–666: the third term of the expansion,
   `∑_{x,y} μ(x) L(x,y) φ(y)²`, is rewritten as `∑_y μ(y) (∑_x L(y,x)) φ(y)²`
   « où la réversibilité a été utilisée pour traiter le troisième terme comme le premier »
   (lines 665–666); both the first and the third terms then vanish (line 662, `0 - … - 0`).
   Objects: those of `ProSto.Markov.SourceExam2425DirichletFreeField` (generator entries
   `exam2425Gen K x y = P(x,y) - 1_{x=y}`, sums over `D̄ = D ∪ ∂D`, `SourceDetailedBalance`).

2. Solution of the problem « Renforcement », line 746: « Nous reconnaissons des urnes de Pólya à
   peine déguisées ». For the linear reinforcement `r(x) = 1 + x` (question 2) the weights
   `(A_n, B_n)` are exactly the ball counts of the Pólya urn of `ch-martingales.tex`
   lines 260–272 (`ProSto.Markov.polyaUrnPath`, one ball added of the drawn colour, start
   `(1,1)`) driven by the shifted uniforms `U'_n = U_{n+1}`, and `M_n = (1+S_n(α))/(n+2)` is the
   urn's white-ball proportion.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

noncomputable section

namespace ProSto.Exams.Census2425

open ProSto.Markov ProSto.Martingales

variable {E : Type*} [Countable E]

omit [Countable E] in
/-- Detailed balance for the real generator entries: `μ(x) L(x,y) = μ(y) L(y,x)`. -/
theorem census_exam2425_gen_detailed_balance (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞)
    (hdb : SourceDetailedBalance μ K) (x y : E) :
    (μ x).toReal * exam2425Gen K x y = (μ y).toReal * exam2425Gen K y x := by
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := Ne.symm h
    simp only [exam2425Gen, h, h', ↓reduceIte, sub_zero]
    exact exam2425_real_detailed_balance K μ hdb x y

omit [Countable E] in
/-- Lines 665–666: by reversibility, the third term is treated like the first:
`∑_{x,y} μ(x) L(x,y) φ(y)² = ∑_y μ(y) (∑_x L(y,x)) φ(y)²` (any finite set of states). -/
theorem census_exam2425_dirichlet_third_term_reversibility (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞)
    (hdb : SourceDetailedBalance μ K) (s : Finset E) (φ : E → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, (μ x).toReal * exam2425Gen K x y * φ y ^ 2) =
      ∑ y ∈ s, (μ y).toReal * (∑ x ∈ s, exam2425Gen K y x) * φ y ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [census_exam2425_gen_detailed_balance K μ hdb x y]

/-- Lines 660–666 (solution of question 4), for `φ` vanishing on `∂D`, sums over `D̄`:
the first term `∑_x μ(x) (∑_y L(x,y)) φ(x)²` vanishes, the third term
`∑_{x,y} μ(x) L(x,y) φ(y)²` equals `∑_y μ(y) (∑_x L(y,x)) φ(y)²` by reversibility and
vanishes too. -/
theorem census_exam2425_dirichlet_first_third_terms (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (μ : E → ℝ≥0∞) (hdb : SourceDetailedBalance μ K)
    (φ : E → ℝ) (hφ : ∀ y ∈ sourceOuterBoundary K D, φ y = 0) :
    (∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * exam2425Gen K x y * φ x ^ 2) =
      ∑ x ∈ (hD.union hB).toFinset,
        (μ x).toReal * (∑ y ∈ (hD.union hB).toFinset, exam2425Gen K x y) * φ x ^ 2 ∧
    (∑ x ∈ (hD.union hB).toFinset,
        (μ x).toReal * (∑ y ∈ (hD.union hB).toFinset, exam2425Gen K x y) * φ x ^ 2) = 0 ∧
    (∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * exam2425Gen K x y * φ y ^ 2) =
      ∑ y ∈ (hD.union hB).toFinset,
        (μ y).toReal * (∑ x ∈ (hD.union hB).toFinset, exam2425Gen K y x) * φ y ^ 2 ∧
    (∑ x ∈ (hD.union hB).toFinset, ∑ y ∈ (hD.union hB).toFinset,
        (μ x).toReal * exam2425Gen K x y * φ y ^ 2) = 0 := by
  set s := (hD.union hB).toFinset
  have hzero : (∑ x ∈ s, (μ x).toReal * (∑ y ∈ s, exam2425Gen K x y) * φ x ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases (hD.union hB).mem_toFinset.mp hx with hxD | hxB
    · rw [(source_exam2425_dirichlet_energy_solution_steps (E := E) K hrow D hD hB μ hdb φ
        hφ).2.2.1 x hxD]; ring
    · rw [hφ x hxB]; ring
  have hfirst : (∑ x ∈ s, ∑ y ∈ s, (μ x).toReal * exam2425Gen K x y * φ x ^ 2) =
      ∑ x ∈ s, (μ x).toReal * (∑ y ∈ s, exam2425Gen K x y) * φ x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hthird := census_exam2425_dirichlet_third_term_reversibility K μ hdb s φ
  exact ⟨hfirst, hzero, hthird, hthird.trans hzero⟩

/-- Line 746, linear reinforcement `r(x) = 1 + x`: the weights `(A_n, B_n)` are the ball counts
of the Pólya urn (`ch-martingales.tex` lines 260–272) driven by `U'_k = U_{k+1}`. -/
theorem census_exam2425_reinforcement_linear_polya_urn (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath reinfLin x0 u n).2 =
      (((polyaUrnPath (fun k => u (k + 1)) n).1 : ℝ),
        ((polyaUrnPath (fun k => u (k + 1)) n).2 : ℝ)) := by
  induction n with
  | zero => simp [reinfPath, polyaUrnPath]
  | succ n ih =>
    have hp : polyaUrnPath (fun k => u (k + 1)) (n + 1) =
        polyaUpdate (polyaUrnPath (fun k => u (k + 1)) n) (u (n + 1)) := rfl
    have hr : reinfPath reinfLin x0 u (n + 1) =
        reinfStep reinfLin (reinfPath reinfLin x0 u n) (u (n + 1)) := rfl
    rw [hp, hr]
    generalize polyaUrnPath (fun k => u (k + 1)) n = P at ih ⊢
    generalize reinfPath reinfLin x0 u n = q at ih ⊢
    obtain ⟨xn, A, B⟩ := q
    obtain ⟨a, b⟩ := P
    simp only [Prod.mk.injEq] at ih
    obtain ⟨rfl, rfl⟩ := ih
    have hfrac : ((polyaWhiteFraction (a, b) : I) : ℝ) = (a : ℝ) / ((a : ℝ) + (b : ℝ)) := rfl
    by_cases h : (u (n + 1) : ℝ) ≤ (a : ℝ) / ((a : ℝ) + (b : ℝ))
    · have h' : u (n + 1) ≤ polyaWhiteFraction (a, b) := by
        rw [← Subtype.coe_le_coe, hfrac]; exact h
      simp only [reinfStep, polyaUpdate, h, h', ↓reduceIte]
      push_cast; ring_nf
    · have h' : ¬ u (n + 1) ≤ polyaWhiteFraction (a, b) := by
        rw [← Subtype.coe_le_coe, hfrac]; exact h
      simp only [reinfStep, polyaUpdate, h, h', ↓reduceIte]
      push_cast; ring_nf

/-- Line 746: the linear-reinforcement proportion `M_n = (1+S_n(α))/(n+2)` is the white-ball
proportion of that Pólya urn. -/
theorem census_exam2425_reinforcement_linear_polya_fraction (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    reinfLinM x0 u n = (polyaWhiteFraction (polyaUrnPath (fun k => u (k + 1)) n) : ℝ) := by
  rw [polya_white_fraction_at_time]
  have h := congrArg Prod.fst (census_exam2425_reinforcement_linear_polya_urn x0 u n)
  rw [source_exam2425_reinforcement_linear_weights] at h
  unfold reinfLinM
  simp only at h
  rw [h]

end ProSto.Exams.Census2425
