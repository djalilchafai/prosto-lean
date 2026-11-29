import ProSto.Markov.TlcFiniFullSourceTheorem
import ProSto.Markov.FiniteMarkovConditionalVarianceBracket
import ProSto.Markov.SourceIidCommonLawChain
import ProSto.Markov.SourceFiniteLiouvilleUniquenessK3
import ProSto.Markov.KolmogorovFullSourceTheorem
import Mathlib.Probability.Moments.Variance

/-! The central limit theorem for finite irreducible Markov chains (`th:tlc-fini`),
the remarks following it, and the first steps of its proof.
Source: `ch-markov.tex`, lines 3637–3675. The chain is the actual source process
`S : SourceMarkovProcess Ω E` (arbitrary initial law `ν = S.initialLaw`) whose
transition is the real matrix `P`; `μ` is an actual invariant probability measure. -/
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal Topology Matrix
set_option linter.deprecated false
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

private theorem row_tsum_c_k3 (P : E → E → ℝ) (row : ∀ x, ∑ y, P x y = 1) :
    ∀ x, ∑' y, P x y = 1 := fun x => by simpa only [tsum_fintype] using row x

/-- Source theorem `th:tlc-fini` (lines 3637–3645): for a `CM(E,ν,P)` on a finite `E`,
irreducible, with invariant law `μ`, for every `f : E → ℝ` the Poisson equation
`Lg = f − μf` has a solution (unique up to a constant), and for every such `g`,
`√n((f(X₀)+⋯+f(X_{n−1}))/n − μf) → 𝒩(0, σ²(f))` in law with
`σ²(f) = μ(P(g²) − (Pg)²) ≥ 0` (independent of the chosen solution `g`). -/
theorem source_markov_tlc_fini_k3 (S : SourceMarkovProcess Ω E) (P : E → E → ℝ)
    (pos : ∀ x y, 0 ≤ P x y) (row : ∀ x, ∑ y, P x y = 1)
    (htransition : S.transition = realKernelENN P) (hirr : SourceMatrixIrreducibleK3 P)
    (μ : Measure E) [hμ : IsProbabilityMeasure μ]
    (hInv : InvariantENNWeight (realKernelENN P) (fun x => μ {x})) (f : E → ℝ) :
    letI := S.probability
    finiteMarkovMean μ f = ∫ x, f x ∂μ ∧
    (∃ g, finiteMarkovGenerator P g = (fun x => f x - finiteMarkovMean μ f)) ∧
    (∀ g g', finiteMarkovGenerator P g = (fun x => f x - finiteMarkovMean μ f) →
      finiteMarkovGenerator P g' = (fun x => f x - finiteMarkovMean μ f) →
      (∃ c : ℝ, ∀ x, g x = g' x + c) ∧
        finiteMarkovPoissonVariance P μ g = finiteMarkovPoissonVariance P μ g') ∧
    (∀ g, finiteMarkovGenerator P g = (fun x => f x - finiteMarkovMean μ f) →
      0 ≤ finiteMarkovPoissonVariance P μ g ∧
      finiteMarkovPoissonVariance P μ g =
        ∫ x, finiteMarkovOperator P (fun y => (g y) ^ 2) x - (finiteMarkovOperator P g x) ^ 2 ∂μ ∧
      (∀ (n : ℕ) ω, finiteMarkovNormalizedSum S μ f n ω =
        Real.sqrt (n : ℝ) * ((∑ k ∈ Finset.range n, f (S.trajectory ω k)) / (n : ℝ) -
          finiteMarkovMean μ f)) ∧
      TendstoInDistribution (finiteMarkovNormalizedSum S μ f) atTop id (fun _ => S.measure)
        (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance P μ g)))) := by
  have h := tlc_fini_full_source_theorem S P pos (row_tsum_c_k3 P row) htransition
    ((sourceMatrixIrreducible_iff_k3 P).1 hirr) μ hμ hInv f
  exact ⟨h.1, h.2.1, h.2.2.1, fun g hg => ⟨(h.2.2.2 g hg).1, (h.2.2.2 g hg).2.1,
    fun _ _ => rfl, (h.2.2.2 g hg).2.2⟩⟩

/-- The law `P(x,·)` as an actual probability measure on `E`. -/
def sourceRowLawK3 (P : E → E → ℝ) (x : E) : Measure E :=
  Measure.sum (fun y => ENNReal.ofReal (P x y) • Measure.dirac y)

theorem sourceRowLawK3_real_singleton (P : E → E → ℝ) (pos : ∀ x y, 0 ≤ P x y) (x y : E) :
    (sourceRowLawK3 P x).real {y} = P x y := by
  have : sourceRowLawK3 P x = sourceReversibleWeightMeasure (fun y => ENNReal.ofReal (P x y)) := rfl
  rw [Measure.real, this, sourceReversibleWeightMeasure_singleton, ENNReal.toReal_ofReal (pos x y)]

theorem sourceRowLawK3_isProbability (P : E → E → ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (x : E) : IsProbabilityMeasure (sourceRowLawK3 P x) := by
  constructor
  change (Measure.sum _) Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => pos x y), row x, ENNReal.ofReal_one]

/-- Source lines 3648–3649 and 3674–3675: `h(x) = P((g − (Pg)(x))²)(x) = P(g²)(x) − ((Pg)(x))²`
is the variance of `g` under the law `P(x,·)` (Mathlib's `variance` for the actual row law). -/
theorem source_step_variance_is_row_variance_k3 (P : E → E → ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (g : E → ℝ) (x : E) :
    finiteMarkovStepVariance P g x =
      finiteMarkovOperator P (fun y => (g y) ^ 2) x - (finiteMarkovOperator P g x) ^ 2 ∧
    finiteMarkovStepVariance P g x = ∑ y, P x y * (g y - finiteMarkovOperator P g x) ^ 2 ∧
    finiteMarkovStepVariance P g x = variance g (sourceRowLawK3 P x) := by
  haveI := sourceRowLawK3_isProbability P pos row x
  refine ⟨rfl, finiteMarkovStepVariance_eq_centered_square P (row_tsum_c_k3 P row) g x, ?_⟩
  have hint (h : E → ℝ) : ∫ y, h y ∂(sourceRowLawK3 P x) = ∑ y, P x y * h y := by
    rw [integral_fintype (Integrable.of_finite)]
    simp [sourceRowLawK3_real_singleton P pos]
  rw [variance_eq_sub (MemLp.of_discrete), hint, hint]
  rfl

/-- Source lines 3651–3655: the i.i.d. case. If every row `P(x,·)` equals `μ`, then `g = −f`
solves `Lg = f − μf` and `σ²(f) = μ(P(g²) − (Pg)²)` is the variance of `f` under `μ`.
Moreover an actual i.i.d. sequence of law `μ` is a `CM(E,μ,P)` with this `P`, and when `μ`
charges every state the theorem yields the i.i.d. CLT
`√n((f(X₀)+⋯+f(X_{n−1}))/n − μf) → 𝒩(0, Var_μ(f))`. -/
theorem source_tlc_fini_iid_specialization_k3 (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) :
    let P : E → E → ℝ := fun _ y => (μ {y}).toReal
    realKernelENN P = iidProbabilityKernel (fun y => μ {y}) ∧
    finiteMarkovGenerator P (fun x => -f x) = (fun x => f x - finiteMarkovMean μ f) ∧
    finiteMarkovPoissonVariance P μ (fun x => -f x) = variance f μ ∧
    ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (X : ℕ → Ω → E),
      (∀ n, Measurable (X n)) → iIndepFun X Q → (∀ n, HasLaw (X n) μ Q) →
      (∃ S : SourceMarkovProcess Ω E, S.measure = Q ∧ S.trajectory = (fun ω n => X n ω) ∧
        S.initialLaw = (fun x => μ {x}) ∧ S.transition = realKernelENN P) ∧
      ((∀ y, 0 < μ {y}) →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * ((∑ k ∈ Finset.range n, f (X k ω)) / (n : ℝ) -
            finiteMarkovMean μ f))
          atTop id (fun _ => Q) (gaussianReal 0 (Real.toNNReal (variance f μ)))) := by
  intro P
  have hmean (h : E → ℝ) : finiteMarkovMean μ h = ∫ y, h y ∂μ :=
    finiteMarkovMean_eq_integral μ inferInstance h
  have hint (h : E → ℝ) : ∫ y, h y ∂μ = ∑ y, (μ {y}).toReal * h y := by
    rw [integral_fintype (Integrable.of_finite)]; simp [Measure.real]
  have hENN : realKernelENN P = iidProbabilityKernel (fun y => μ {y}) := by
    funext x y; simp [realKernelENN, P, iidProbabilityKernel, ENNReal.ofReal_toReal (measure_ne_top μ {y})]
  have hop (h : E → ℝ) (x : E) : finiteMarkovOperator P h x = finiteMarkovMean μ h := by
    rw [finiteMarkovOperator_apply, hmean, hint]
  have hgen : finiteMarkovGenerator P (fun x => -f x) = (fun x => f x - finiteMarkovMean μ f) := by
    funext x
    change finiteMarkovOperator P (fun x => -f x) x - (-f x) = _
    rw [hop, show (fun x => -f x) = -f from rfl, map_neg]; ring
  have hvar : finiteMarkovPoissonVariance P μ (fun x => -f x) = variance f μ := by
    have hsv (x : E) : finiteMarkovStepVariance P (fun x => -f x) x =
        finiteMarkovMean μ (fun y => (f y) ^ 2) - (finiteMarkovMean μ f) ^ 2 := by
      change finiteMarkovOperator P _ x - (finiteMarkovOperator P _ x) ^ 2 = _
      rw [hop, hop, show (fun x => -f x) = -f from rfl, map_neg]
      simp only [Pi.neg_apply, neg_sq]
    rw [finiteMarkovPoissonVariance, show finiteMarkovStepVariance P (fun x => -f x) =
      fun _ => finiteMarkovMean μ (fun y => (f y) ^ 2) - (finiteMarkovMean μ f) ^ 2 from funext hsv,
      finiteMarkovMean_const μ inferInstance, variance_eq_sub (MemLp.of_discrete), hmean, hmean]
    rfl
  refine ⟨hENN, hgen, hvar, fun Q _ X hm hi hl => ?_⟩
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := iid_common_law_original_chain Q μ X hm hi hl
  have hS4' : S.transition = realKernelENN P := hS4.trans hENN.symm
  refine ⟨⟨S, hS1, hS2, hS3, hS4'⟩, fun hpos => ?_⟩
  have pos : ∀ x y, 0 ≤ P x y := fun _ _ => ENNReal.toReal_nonneg
  have row : ∀ x, ∑ y, P x y = 1 := by
    intro x
    have h1 := hint (fun _ => (1 : ℝ))
    simp only [integral_const, mul_one, smul_eq_mul, probReal_univ] at h1
    exact h1.symm
  have hirr : SourceMatrixIrreducibleK3 P := by
    refine (sourceMatrixIrreducible_iff_k3 P).2 fun x y => ⟨1, le_rfl, ?_⟩
    simp only [realKernelPower, realKernelComp, tsum_fintype, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact ENNReal.toReal_pos (hpos y).ne' (measure_ne_top μ {y})
  have hInv : InvariantENNWeight (realKernelENN P) (fun x => μ {x}) := by
    intro y
    rw [hENN]
    simp only [iidProbabilityKernel]
    rw [ENNReal.tsum_mul_left]
    have : (∑' x, μ {x}) = 1 := by
      rw [tsum_fintype]
      have := sum_measure_singleton (s := (Finset.univ : Finset E)) (μ := μ)
      simpa using this
    rw [this, mul_one]
  have h := (source_markov_tlc_fini_k3 S P pos row hS4' hirr μ hInv f).2.2.2 _ hgen
  have hfun : finiteMarkovNormalizedSum S μ f =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) * ((∑ k ∈ Finset.range n, f (X k ω)) / (n : ℝ) -
        finiteMarkovMean μ f) := by
    funext n ω; rw [finiteMarkovNormalizedSum, hS2]
  have hT := h.2.2.2
  rw [hfun, hvar] at hT
  convert hT using 2
  exact hS1.symm

/-- Source line 3658: by translation one may assume `μf = 0`: the normalized sum and the
Poisson equation are unchanged when `f` is replaced by `f₀ = f − μf`, and `μf₀ = 0`. -/
theorem source_tlc_centering_wlog_k3 (S : SourceMarkovProcess Ω E) (P : E → E → ℝ)
    (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) :
    let f₀ : E → ℝ := fun x => f x - finiteMarkovMean μ f
    finiteMarkovMean μ f₀ = 0 ∧
    finiteMarkovNormalizedSum S μ f₀ = finiteMarkovNormalizedSum S μ f ∧
    (fun x => f₀ x - finiteMarkovMean μ f₀) = (fun x => f x - finiteMarkovMean μ f) := by
  intro f₀
  have h0 : finiteMarkovMean μ f₀ = 0 := by
    change finiteMarkovMean μ (f - fun _ => finiteMarkovMean μ f) = 0
    rw [map_sub, finiteMarkovMean_const μ inferInstance, sub_self]
  refine ⟨h0, ?_, ?_⟩
  · funext n ω
    simp only [finiteMarkovNormalizedSum, h0, f₀, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  · funext x; simp [h0, f₀]

/-- Source lines 3659–3665: all functions on the finite `E` are bounded and integrable for all
the laws, and `M₀ = 0`, `Mₙ = g(Xₙ) − g(X₀) − ∑_{k=1}^n (Lg)(X_{k−1})` is a square-integrable
martingale for the natural filtration of the actual chain. -/
theorem source_tlc_compensated_martingale_k3 (S : SourceMarkovProcess Ω E) (P : E → E → ℝ)
    (pos : ∀ x y, 0 ≤ P x y) (row : ∀ x, ∑ y, P x y = 1)
    (htransition : S.transition = realKernelENN P) (g : E → ℝ) :
    (∃ C, 0 ≤ C ∧ ∀ x, |g x| ≤ C) ∧
    (∀ (ρ : Measure E), IsFiniteMeasure ρ → Integrable g ρ) ∧
    finiteMarkovCompensated S P g 0 = 0 ∧
    (∀ n ω, finiteMarkovCompensated S P g n ω = g (S.trajectory ω n) - g (S.trajectory ω 0) -
      ∑ k ∈ Finset.Icc 1 n, finiteMarkovGenerator P g (S.trajectory ω (k - 1))) ∧
    Martingale (finiteMarkovCompensated S P g) (sourceMarkovProcessFiltration S) S.measure ∧
    ∀ n, MemLp (finiteMarkovCompensated S P g n) 2 S.measure := by
  refine ⟨finiteMarkov_test_bound g, fun ρ _ => finiteMarkov_test_integrable ρ g,
    finiteMarkovCompensated_zero S P g, fun n ω => ?_,
    finiteMarkovCompensated_martingale S P pos (row_tsum_c_k3 P row) htransition g,
    finiteMarkovCompensated_memLp S P g⟩
  have hs : ∑ k ∈ Finset.Icc 1 n, finiteMarkovGenerator P g (S.trajectory ω (k - 1)) =
      ∑ k ∈ Finset.range n, finiteMarkovGenerator P g (S.trajectory ω k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, Nat.add_sub_cancel]
  rw [hs]
  rfl

/-- Source lines 3666–3675: the increasing process (oblique bracket) of `M`:
`⟨M⟩_n = ∑_{k=1}^n E((M_k − M_{k−1})² | F_{k−1})` with
`M_k − M_{k−1} = g(X_k) − g(X_{k−1}) − (Lg)(X_{k−1}) = g(X_k) − (Pg)(X_{k−1})`,
each conditional expectation (given `F_{k−1}`, and also given `X_{k−1}` alone) is a.s.
`h(X_{k−1})` with `h(x) = P(g²)(x) − ((Pg)(x))² = Var_{P(x,·)}(g)`, so a.s. for all `n`,
`⟨M⟩_n = ∑_{k=1}^n h(X_{k−1})`. Indices: the Lean increment `k` is the source's `k+1`. -/
theorem source_tlc_bracket_k3 (S : SourceMarkovProcess Ω E) (P : E → E → ℝ)
    (pos : ∀ x y, 0 ≤ P x y) (row : ∀ x, ∑ y, P x y = 1)
    (htransition : S.transition = realKernelENN P) (g : E → ℝ) :
    (∀ n, ProSto.Martingales.obliqueBracket (sourceMarkovProcessFiltration S) S.measure
        (finiteMarkovCompensated S P g) n =
      ∑ k ∈ Finset.range n, S.measure[(fun ω => (finiteMarkovCompensated S P g (k + 1) ω -
        finiteMarkovCompensated S P g k ω) ^ 2) | sourceMarkovProcessFiltration S k]) ∧
    (∀ k ω, finiteMarkovCompensated S P g (k + 1) ω - finiteMarkovCompensated S P g k ω =
      g (S.trajectory ω (k + 1)) - g (S.trajectory ω k) -
        finiteMarkovGenerator P g (S.trajectory ω k) ∧
      finiteMarkovCompensated S P g (k + 1) ω - finiteMarkovCompensated S P g k ω =
      g (S.trajectory ω (k + 1)) - finiteMarkovOperator P g (S.trajectory ω k)) ∧
    (∀ k, S.measure[(fun ω => (finiteMarkovCompensated S P g (k + 1) ω -
        finiteMarkovCompensated S P g k ω) ^ 2) | sourceMarkovProcessFiltration S k]
        =ᵐ[S.measure] fun ω => finiteMarkovStepVariance P g (S.trajectory ω k)) ∧
    (∀ k, S.measure[(fun ω => (finiteMarkovCompensated S P g (k + 1) ω -
        finiteMarkovCompensated S P g k ω) ^ 2) |
          MeasurableSpace.comap (fun ω => S.trajectory ω k) inferInstance]
        =ᵐ[S.measure] fun ω => finiteMarkovStepVariance P g (S.trajectory ω k)) ∧
    (∀ x, finiteMarkovStepVariance P g x = variance g (sourceRowLawK3 P x)) ∧
    ∀ᵐ ω ∂S.measure, ∀ n, ProSto.Martingales.obliqueBracket (sourceMarkovProcessFiltration S)
      S.measure (finiteMarkovCompensated S P g) n ω =
        ∑ k ∈ Finset.range n, finiteMarkovStepVariance P g (S.trajectory ω k) := by
  letI := S.probability
  have hrow' := row_tsum_c_k3 P row
  have hinc := finiteMarkov_bracket_increment S P pos hrow' htransition g
  refine ⟨fun n => rfl, fun k ω => ⟨?_, finiteMarkovCompensated_increment S P g k ω⟩, hinc,
    fun k => ?_, fun x => (source_step_variance_is_row_variance_k3 P pos row g x).2.2,
    finiteMarkov_bracket_sum S P pos hrow' htransition g⟩
  · rw [finiteMarkovCompensated_increment]
    change _ = _ - _ - (finiteMarkovOperator P g (S.trajectory ω k) - g (S.trajectory ω k))
    ring
  · let ℱ := sourceMarkovProcessFiltration S
    have hXk := sourceMarkovProcess_coordinate_adapted S k
    have hle : MeasurableSpace.comap (fun ω => S.trajectory ω k) inferInstance ≤ ℱ k :=
      hXk.comap_le
    have h1 := condExp_condExp_of_le (μ := S.measure)
      (f := fun ω => (finiteMarkovCompensated S P g (k + 1) ω -
        finiteMarkovCompensated S P g k ω) ^ 2) hle (ℱ.le k)
    have h2 : S.measure[S.measure[(fun ω => (finiteMarkovCompensated S P g (k + 1) ω -
        finiteMarkovCompensated S P g k ω) ^ 2) | ℱ k] |
          MeasurableSpace.comap (fun ω => S.trajectory ω k) inferInstance] =ᵐ[S.measure]
        S.measure[(fun ω => finiteMarkovStepVariance P g (S.trajectory ω k)) |
          MeasurableSpace.comap (fun ω => S.trajectory ω k) inferInstance] :=
      condExp_congr_ae (hinc k)
    have hmeas : StronglyMeasurable[MeasurableSpace.comap (fun ω => S.trajectory ω k) inferInstance]
        (fun ω => finiteMarkovStepVariance P g (S.trajectory ω k)) :=
      ((measurable_of_countable (finiteMarkovStepVariance P g)).comp
        (comap_measurable (fun ω => S.trajectory ω k))).stronglyMeasurable
    have h3 := condExp_of_stronglyMeasurable (μ := S.measure) (hle.trans (ℱ.le k)) hmeas
      (finiteMarkov_coordinate_integrable S (finiteMarkovStepVariance P g) k)
    filter_upwards [h1, h2] with ω e1 e2
    rw [← e1, e2, h3]

end ProSto.Markov
