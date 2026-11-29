import ProSto.Gaussian.SourceGaussianARInnovationRecursion
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ProductMeasure

/-! The predictable and martingale parts of the Gaussian autoregression in
the 2025–2026 midterm, with the initial innovation in both sum orders. -/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

private theorem sum_ar_history {Ω : Type*} (θ : ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), θ ^ (k - j) * ε j ω) =
      ∑ j ∈ Finset.range n, ε j ω * ∑ l ∈ Finset.range (n - j), θ ^ l := by
  have hswap := Finset.sum_Ico_Ico_comm 0 n (fun j k => θ ^ (k - j) * ε j ω)
  simp only [Nat.Ico_zero_eq_range] at hswap
  rw [← hswap]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_comm]

/-- Original innovation filtration and Doob parts. The martingale part is
the unweighted innovation sum including ε₀. All the identities hold on
one event simultaneously at every time. -/
theorem gaussian_ar_exam_doob_parts {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, StronglyMeasurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let F := Filtration.natural ε hm
    let X := gaussianARFromInnovations θ ε
    Martingale (martingalePart X F P) F P ∧ IsStronglyPredictable F (predictablePart X F P) ∧
    ∀ᵐ ω ∂P, ∀ n,
      predictablePart X F P n ω = (θ - 1) * ∑ k ∈ Finset.range n, X k ω ∧
      predictablePart X F P n ω = (θ - 1) *
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), θ ^ (k-j) * ε j ω ∧
      predictablePart X F P n ω = (θ - 1) *
        ∑ j ∈ Finset.range n, ε j ω * ∑ l ∈ Finset.range (n-j), θ ^ l ∧
      martingalePart X F P n ω = ∑ j ∈ Finset.range (n+1), ε j ω := by
  let F := Filtration.natural ε hm
  let X := gaussianARFromInnovations θ ε
  have hei (k : ℕ) : Integrable (ε k) P :=
    (hl k).integrable ((memLp_id_gaussianReal 2).integrable (by norm_num))
  have hmean (k : ℕ) : ∫ ω, ε k ω ∂P = 0 := (hl k).integral_eq.trans integral_id_gaussianReal
  have hadε : StronglyAdapted F ε := Filtration.stronglyAdapted_natural _
  have had : StronglyAdapted F X := by
    intro k
    induction k with
    | zero => exact hadε 0
    | succ k ih => exact ((ih.mono (F.mono (Nat.le_succ k))).const_mul θ).add (hadε (k+1))
  have hI (n : ℕ) : Integrable (X n) P := by
    induction n with
    | zero => exact hei 0
    | succ n ih => exact (ih.const_mul θ).add (hei (n+1))
  have hd (n : ℕ) : P[X (n+1) - X n | F n] =ᵐ[P] fun ω => (θ - 1) * X n ω := by
    let Z := fun ω => (θ - 1) * X n ω
    have heq : X (n+1) - X n = Z + ε (n+1) := by
      funext ω
      change θ * X n ω + ε (n+1) ω - X n ω = (θ - 1) * X n ω + ε (n+1) ω
      ring
    rw [heq]
    have hnew := iIndepFun.condExp_natural_ae_eq_of_lt hm hi (Nat.lt_succ_self n)
    have hp := condExp_of_stronglyMeasurable (F.le n) ((had n).const_mul (θ-1)) ((hI n).const_mul (θ-1))
    filter_upwards [condExp_add ((hI n).const_mul (θ-1)) (hei (n+1)) (F n), hnew] with ω hadd hn
    change P[Z + ε (n+1) | F n] ω = Z ω
    rw [hadd]
    change P[Z | F n] ω + P[ε (n+1) | F n] ω = Z ω
    rw [hp, hn, hmean]; simp [Z]
  obtain ⟨_, _, hexp, _, _⟩ := source_gaussian_ar_innovation_recursion P θ ε hi hl
  refine ⟨martingale_martingalePart had hI, ?_, ?_⟩
  · exact isPredictable_predictablePart
  filter_upwards [ae_all_iff.mpr hd] with ω hω
  have hA (n : ℕ) : predictablePart X F P n ω = (θ-1) * ∑ k ∈ Finset.range n, X k ω := by
    simp only [predictablePart, Finset.sum_apply, hω, Finset.mul_sum]
  have hM (n : ℕ) : X n ω - (θ-1) * ∑ k ∈ Finset.range n, X k ω =
      ∑ j ∈ Finset.range (n+1), ε j ω := by
    induction n with
    | zero => simp [X, gaussianARFromInnovations]
    | succ n ih =>
      rw [Finset.sum_range_succ (f := fun j => ε j ω), ← ih, Finset.sum_range_succ]
      change θ * X n ω + ε (n+1) ω - _ = _
      ring
  intro n
  have hdouble : predictablePart X F P n ω = (θ - 1) *
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k+1), θ^(k-j) * ε j ω := by
    rw [hA n]
    simp only [X, hexp]
  refine ⟨hA n, hdouble, hdouble.trans (congrArg ((θ-1) * ·) (sum_ar_history θ ε n ω)), ?_⟩
  change X n ω - predictablePart X F P n ω = _
  rw [hA, hM]

/-- The two printed expansions, each starting at innovation index one, are
both wrong at the first step for every θ ≠ 1. The mismatch occurs almost
surely on the original space because ε₀ has an atomless Gaussian law. -/
theorem gaussian_ar_exam_omitted_initial_fails {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : θ ≠ 1) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, StronglyMeasurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let F := Filtration.natural ε hm
    let A := predictablePart (gaussianARFromInnovations θ ε) F P
    ∀ᵐ ω ∂P, A 1 ω = (θ-1) * ε 0 ω ∧
      A 1 ω ≠ (θ-1) * ∑ k ∈ Finset.range 1,
        ∑ j ∈ Finset.Ico 1 (k+1), θ ^ (k-j) * ε j ω ∧
      A 1 ω ≠ (θ-1) * ∑ j ∈ Finset.Ico 1 1,
        ε j ω * ∑ l ∈ Finset.range (1-j), θ ^ l := by
  let := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : NNReal) ≠ 0)
  have hn : ∀ᵐ ω ∂P, ε 0 ω ≠ 0 :=
    (hl 0).ae_iff (by fun_prop) |>.mpr ((gaussianReal 0 1).ae_ne 0)
  filter_upwards [(gaussian_ar_exam_doob_parts P θ ε hm hi hl).2.2, hn] with ω hω hne
  have eq := (hω 1).1
  simp only [Finset.sum_range_one, gaussianARFromInnovations] at eq
  simp [eq, sub_ne_zero.mpr hθ, hne]

/-- A concrete probability model for the printed error. At θ=0 the actual
compensator starts with −ε₀, which differs from the empty printed sums. -/
theorem gaussian_ar_exam_doob_canonical_counterexample :
    let P := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    let ε (n : ℕ) (ω : ℕ → ℝ) := ω n
    let F := Filtration.natural ε (fun k => (measurable_pi_apply k).stronglyMeasurable)
    let A := predictablePart (gaussianARFromInnovations 0 ε) F P
    ∀ᵐ ω ∂P, A 1 ω = -ω 0 ∧ A 1 ω ≠ 0 := by
  intro P ε F A
  have hi : iIndepFun ε P :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hl (n : ℕ) : HasLaw (ε n) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  filter_upwards [gaussian_ar_exam_omitted_initial_fails P 0 (by norm_num) ε
    (fun k => (measurable_pi_apply k).stronglyMeasurable) hi hl] with ω h
  exact ⟨by simpa [A, F, ε] using h.1, by simpa [A, F, ε] using h.2.2⟩

end ProSto.Gaussian
