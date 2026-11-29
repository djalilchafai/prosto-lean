import ProSto.Martingales.SourceDoobDecompositionStatement
import ProSto.Martingales.SourceIndependentSumMartingale
import ProSto.Martingales.SourceIndependentSquareSumMartingale
import ProSto.Martingales.ContinuousTrueL2BracketFootnote

/-!
# Remarks after the Doob decomposition: brackets and a finite maximum

Source: `ch-martingales.tex:1393–1396` (bracket of a centred random walk),
`1410–1414` (polarisation of the compensator of `M M'`), `1420–1429` (right
bracket `[M]`, its compensator `⟨M⟩`, the first footnote sentence on
continuous martingales) and `1484–1487` (finite maximum in `Lᵖ`).
Not covered here: the Hilbert-space sentence of lines 1414–1418 and the
càdlàg/BDG/Itô footnote sentences of lines 1430–1436.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ## Right brackets, lines 1420–1423 -/

/-- `[X]ₙ := ∑_{k=1}^n (X_k - X_{k-1})²`. -/
def sourceRightBracket (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (X k ω - X (k - 1) ω) ^ 2

/-- `[X,Y]ₙ := ∑_{k=1}^n (X_k - X_{k-1})(Y_k - Y_{k-1})`. -/
def sourceRightCrossBracket (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (X k ω - X (k - 1) ω) * (Y k ω - Y (k - 1) ω)

theorem sourceRightBracket_eq_range (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourceRightBracket X n ω = ∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2 := by
  rw [sourceRightBracket, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  rw [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega]

/-- Lines 1420–1423: `[X,X] = [X]`, the polarisation identity
`[X,Y]ₙ = ¼([X+Y,X+Y]ₙ - [X-Y,X-Y]ₙ)`, and, for square-integrable `X, Y`,
integrability of `[X]ₙ` and `[X,Y]ₙ`. -/
theorem source_right_bracket_polarization (X Y : ℕ → Ω → ℝ) :
    (∀ n ω, sourceRightCrossBracket X X n ω = sourceRightBracket X n ω) ∧
    (∀ n ω, sourceRightCrossBracket X Y n ω =
      1 / 4 * (sourceRightCrossBracket (X + Y) (X + Y) n ω -
        sourceRightCrossBracket (X - Y) (X - Y) n ω)) ∧
    ((∀ k, MemLp (X k) 2 μ) → (∀ k, MemLp (Y k) 2 μ) → ∀ n,
      Integrable (sourceRightBracket X n) μ ∧ Integrable (sourceRightCrossBracket X Y n) μ) := by
  refine ⟨fun n ω => ?_, fun n ω => ?_, fun hX hY n => ⟨?_, ?_⟩⟩
  · simp only [sourceRightCrossBracket, sourceRightBracket, sq]
  · simp only [sourceRightCrossBracket, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · unfold sourceRightBracket
    refine integrable_finsetSum _ fun k _ => ?_
    exact ((hX k).sub (hX (k - 1))).integrable_sq
  · unfold sourceRightCrossBracket
    refine integrable_finsetSum _ fun k _ => ?_
    exact ((hX k).sub (hX (k - 1))).integrable_mul ((hY k).sub (hY (k - 1)))

/-! ## `[M]` is a submartingale with compensator `⟨M⟩`, lines 1424–1429 -/

theorem source_obliqueBracket_stronglyMeasurable (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (obliqueBracket ℱ μ M n) := by
  unfold obliqueBracket
  refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
  exact stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hk).le)

/-- Lines 1424–1429: for a square-integrable martingale, `E[M]ₙ = E(Mₙ² - M₀²)
= E⟨M⟩ₙ`; `[M]` is a nonnegative (pointwise increasing) submartingale; `[M] - ⟨M⟩`
is a martingale; and `⟨M⟩` is the compensator (increasing process) of `[M]`.
The footnote's first sentence is `source_continuous_brackets_coincide`. -/
theorem source_right_bracket_compensator [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (∀ n, ∫ ω, sourceRightBracket M n ω ∂μ = ∫ ω, M n ω ^ 2 - M 0 ω ^ 2 ∂μ ∧
      ∫ ω, M n ω ^ 2 - M 0 ω ^ 2 ∂μ = ∫ ω, obliqueBracket ℱ μ M n ω ∂μ) ∧
    (∀ n ω, 0 ≤ sourceRightBracket M n ω) ∧ (∀ ω, Monotone fun n => sourceRightBracket M n ω) ∧
    Submartingale (sourceRightBracket M) ℱ μ ∧
    Martingale (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω) ℱ μ ∧
    (∀ n, obliqueBracket ℱ μ M n =ᵐ[μ] doobExistencePredictablePart ℱ μ (sourceRightBracket M) n) := by
  have hR : ∀ n, sourceRightBracket M n = fun ω => ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) ^ 2 :=
    fun n => funext (sourceRightBracket_eq_range M n)
  have hRi : ∀ n, Integrable (sourceRightBracket M n) μ := fun n =>
    ((source_right_bracket_polarization M M (μ := μ)).2.2 hL2 hL2 n).1
  have hRa : StronglyAdapted ℱ (sourceRightBracket M) := fun n => by
    rw [hR n]
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
    have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
    exact (((hM.stronglyMeasurable (k + 1)).mono (ℱ.mono hk')).sub
      ((hM.stronglyMeasurable k).mono (ℱ.mono (by omega)))).pow 2
  have hBi : ∀ n, Integrable (obliqueBracket ℱ μ M n) μ := fun n => by
    unfold obliqueBracket
    exact integrable_finsetSum' _ fun k _ => integrable_condExp
  have hBa : StronglyAdapted ℱ (obliqueBracket ℱ μ M) := fun n =>
    source_obliqueBracket_stronglyMeasurable ℱ M n
  have hinc : ∀ i, sourceRightBracket M (i + 1) - sourceRightBracket M i =
      fun ω => (M (i + 1) ω - M i ω) ^ 2 := fun i => by
    funext ω; simp only [Pi.sub_apply, hR, Finset.sum_range_succ]; ring
  have hdi : ∀ i, Integrable (fun ω => (M (i + 1) ω - M i ω) ^ 2) μ := fun i =>
    ((hL2 (i + 1)).sub (hL2 i)).integrable_sq
  have hmart : Martingale (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω) ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun n => (hRa n).sub (hBa n))
      (fun n => (hRi n).sub (hBi n)) fun i => ?_
    have heq : (fun ω => sourceRightBracket M (i + 1) ω - obliqueBracket ℱ μ M (i + 1) ω) -
        (fun ω => sourceRightBracket M i ω - obliqueBracket ℱ μ M i ω) =
        (fun ω => (M (i + 1) ω - M i ω) ^ 2) - obliqueBracketIncrement ℱ μ M i := by
      funext ω
      have h1 := congrFun (hinc i) ω
      simp only [Pi.sub_apply] at h1 ⊢
      simp only [obliqueBracket, Finset.sum_range_succ, Finset.sum_apply]
      linarith
    rw [heq]
    have hc : μ[obliqueBracketIncrement ℱ μ M i | ℱ i] = obliqueBracketIncrement ℱ μ M i :=
      condExp_of_stronglyMeasurable (ℱ.le i) stronglyMeasurable_condExp integrable_condExp
    simp only [obliqueBracketIncrement] at hc ⊢
    filter_upwards [condExp_sub (hdi i) (integrable_condExp (m := ℱ i) (μ := μ)
      (f := fun ω => (M (i + 1) ω - M i ω) ^ 2)) (ℱ i)] with ω h
    rw [h, Pi.sub_apply, hc, sub_self]; rfl
  have hnonneg : ∀ n ω, 0 ≤ sourceRightBracket M n ω := fun n ω => by
    rw [sourceRightBracket]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hmono : ∀ ω, Monotone fun n => sourceRightBracket M n ω := fun ω =>
    monotone_nat_of_le_succ fun n => by
      have := congrFun (hinc n) ω
      simp only [Pi.sub_apply] at this
      nlinarith [sq_nonneg (M (n + 1) ω - M n ω)]
  have hsub : Submartingale (sourceRightBracket M) ℱ μ := by
    refine submartingale_of_condExp_sub_nonneg_nat hRa hRi fun i => ?_
    rw [hinc i]
    exact condExp_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
  have hR0 : sourceRightBracket M 0 = 0 := by funext ω; simp [sourceRightBracket]
  have hB0 : obliqueBracket ℱ μ M 0 = 0 := by simp [obliqueBracket]
  have hEdiff : ∀ n, ∫ ω, sourceRightBracket M n ω ∂μ = ∫ ω, obliqueBracket ℱ μ M n ω ∂μ := by
    intro n
    have h := hmart.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, hR0, hB0, Pi.zero_apply, sub_zero, integral_zero] at h
    rw [integral_sub (hRi n) (hBi n)] at h
    linarith
  have hEB := integral_obliqueBracket_eq_secondMoment_sub ℱ M hM hL2
  have hEsq : ∀ n, ∫ ω, M n ω ^ 2 - M 0 ω ^ 2 ∂μ = ∫ ω, M n ω ^ 2 ∂μ - ∫ ω, M 0 ω ^ 2 ∂μ :=
    fun n => integral_sub (hL2 n).integrable_sq (hL2 0).integrable_sq
  refine ⟨fun n => ⟨by rw [hEdiff n, hEB n, hEsq n], by rw [hEsq n, hEB n]⟩, hnonneg, hmono, hsub,
    hmart, fun n => ?_⟩
  have hu := doobPredictableComponent_unique ℱ (sourceRightBracket M)
    (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω) (obliqueBracket ℱ μ M)
    hRi hmart (fun n => by
      unfold obliqueBracket
      refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
      exact stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
    hB0 (fun n => Eventually.of_forall fun ω => by rw [hR0]; simp) n
  exact hu

/-! ## The first footnote sentence, lines 1428–1429 -/

/-- Footnote, lines 1428–1429: for a continuous-time, square-integrable
martingale with continuous paths, the predictable bracket (compensator of
`M²`) is the actual quadratic variation, and every quadratic variation agrees
with it (thin binding to the accepted continuous-time theorem). -/
theorem source_continuous_brackets_coincide {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F A ∧ (∀ ω, A 0 ω = 0) ∧
      IsSourceContinuousBracket F P M A ∧ IsSourceContinuousQuadraticVariation F P M A ∧
      Martingale (fun t ω => (M t ω) ^ 2 - A t ω) F P ∧
      ∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M C →
        (∀ᵐ ω ∂P, ∀ t, C t ω = A t ω) := by
  obtain ⟨A, h1, h2', h3, h4, h5, _, _, h8⟩ :=
    continuousTrueL2_brackets_continuous_footnote P F M hM hc h2
  exact ⟨A, h1, h2', h3, h4, h5, fun C hC => (h8 C hC).1⟩

/-! ## Polarisation of the compensator, lines 1410–1414 -/

theorem source_doobPart_linear [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Y Z : ℕ → Ω → ℝ) (hY : ∀ n, Integrable (Y n) μ) (hZ : ∀ n, Integrable (Z n) μ) (c : ℝ)
    (n : ℕ) :
    doobExistencePredictablePart ℱ μ (fun k ω => c * (Y k ω - Z k ω)) n =ᵐ[μ]
      fun ω => c * (doobExistencePredictablePart ℱ μ Y n ω -
        doobExistencePredictablePart ℱ μ Z n ω) := by
  have hk : ∀ k, μ[(fun ω => c * (Y (k + 1) ω - Z (k + 1) ω) - c * (Y k ω - Z k ω)) | ℱ k] =ᵐ[μ]
      fun ω => c * (μ[(fun ω => Y (k + 1) ω - Y k ω) | ℱ k] ω -
        μ[(fun ω => Z (k + 1) ω - Z k ω) | ℱ k] ω) := fun k => by
    have hdY : Integrable (fun ω => Y (k + 1) ω - Y k ω) μ := (hY (k + 1)).sub (hY k)
    have hdZ : Integrable (fun ω => Z (k + 1) ω - Z k ω) μ := (hZ (k + 1)).sub (hZ k)
    have heq : (fun ω => c * (Y (k + 1) ω - Z (k + 1) ω) - c * (Y k ω - Z k ω)) =
        c • ((fun ω => Y (k + 1) ω - Y k ω) - (fun ω => Z (k + 1) ω - Z k ω)) := by
      funext ω; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [heq]
    filter_upwards [condExp_smul c ((fun ω => Y (k + 1) ω - Y k ω) -
      (fun ω => Z (k + 1) ω - Z k ω)) (ℱ k) (μ := μ), condExp_sub hdY hdZ (ℱ k) (μ := μ)]
      with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, Pi.sub_apply]
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  simp only [doobExistencePredictablePart, Finset.sum_apply]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hω k

/-- Lines 1410–1414: for two square-integrable martingales of the same
filtration, `(Mₙ M'ₙ)` is adapted and integrable, `MM' - A` is a martingale
for its compensator `A = ⟨M,M'⟩`, and `⟨M,M'⟩ₙ = ¼(⟨M+M'⟩ₙ - ⟨M-M'⟩ₙ)` a.s. -/
theorem source_cross_bracket_polarization [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M M' : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hM' : Martingale M' ℱ μ)
    (h2 : ∀ n, MemLp (M n) 2 μ) (h2' : ∀ n, MemLp (M' n) 2 μ) :
    (∀ n, StronglyMeasurable[ℱ n] (fun ω => M n ω * M' n ω)) ∧
    (∀ n, Integrable (fun ω => M n ω * M' n ω) μ) ∧
    Martingale (fun n ω => M n ω * M' n ω -
      doobExistencePredictablePart ℱ μ (fun k ω => M k ω * M' k ω) n ω) ℱ μ ∧
    ∀ n, doobExistencePredictablePart ℱ μ (fun k ω => M k ω * M' k ω) n =ᵐ[μ]
      fun ω => 1 / 4 * (obliqueBracket ℱ μ (M + M') n ω - obliqueBracket ℱ μ (M - M') n ω) := by
  have hmeas : ∀ n, StronglyMeasurable[ℱ n] (fun ω => M n ω * M' n ω) := fun n =>
    (hM.stronglyMeasurable n).mul (hM'.stronglyMeasurable n)
  have hint : ∀ n, Integrable (fun ω => M n ω * M' n ω) μ := fun n =>
    (h2 n).integrable_mul (h2' n)
  refine ⟨hmeas, hint, (source_doob_decomposition_i ℱ _ hint hmeas).2.2.2.2.2.2.2.2.1, fun n => ?_⟩
  have hS := (doobDecomposition_source_bracket ℱ (M + M') (hM.add hM')
    fun n => (h2 n).add (h2' n)).1 n
  have hD := (doobDecomposition_source_bracket ℱ (M - M') (hM.sub hM')
    fun n => (h2 n).sub (h2' n)).1 n
  have hpol : (fun k ω => M k ω * M' k ω) =
      fun k ω => 1 / 4 * ((fun k ω => (M + M') k ω ^ 2) k ω - (fun k ω => (M - M') k ω ^ 2) k ω) := by
    funext k ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hpol]
  have hlin := source_doobPart_linear ℱ (fun k ω => (M + M') k ω ^ 2) (fun k ω => (M - M') k ω ^ 2)
    (fun n => ((h2 n).add (h2' n)).integrable_sq) (fun n => ((h2 n).sub (h2' n)).integrable_sq)
    (1 / 4) n
  filter_upwards [hlin, hS, hD] with ω h1 h3 h4
  rw [h1, h3, h4]

/-! ## Centred random walk, lines 1393–1396 -/

/-- Lines 1393–1396: for `Mₙ = Z₁ + ⋯ + Zₙ` with independent centred steps of
variance `σ²` (in particular i.i.d. ones), on the natural filtration of the
walk, `M` and `Mₙ² - σ² n` are martingales and the increasing process is the
deterministic `⟨M⟩ₙ = σ² n` almost surely. Steps are indexed from `0`. -/
theorem source_square_walk_bracket (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P) (h2 : ∀ n, MemLp (Z n) 2 P)
    (σ : ℝ) (hmean : ∀ n, ∫ ω, Z n ω ∂P = 0) (hvar : ∀ n, Var[Z n; P] = σ ^ 2) :
    let M := simpleWalkPath Z
    let F := Filtration.natural M (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    Martingale M F P ∧ Martingale (fun n ω => M n ω ^ 2 - σ ^ 2 * n) F P ∧
    ∀ n, obliqueBracket F P M n =ᵐ[P] fun _ => σ ^ 2 * n := by
  intro M F
  have hI : ∀ n, Integrable (Z n) P := fun n => (h2 n).integrable one_le_two
  have hshift := source_natural_deterministic_shift (simpleWalkPath Z)
    (simpleWalkPath_measurable Z hm) (fun _ => 0)
  obtain ⟨-, -, -, -, -, -, hmart, -⟩ := source_independent_sum_martingale P Z hm hi hI 0 0 hmean
  have hMM : Martingale M F P := by
    have hf : (fun n ω => simpleWalkPath Z n ω + 0 - (n : ℝ) * 0) = M := by
      funext n ω; simp [M]
    have hFF : Filtration.natural (fun n ω => simpleWalkPath Z n ω + 0)
        (fun n => ((simpleWalkPath_measurable Z hm n).add measurable_const).stronglyMeasurable) = F :=
      hshift
    rw [hf, hFF] at hmart
    exact hmart
  have hsq := source_independent_square_sum_martingale P Z hm hi h2 0 σ hmean hvar
  have hQ : Martingale (fun n ω => M n ω ^ 2 - σ ^ 2 * n) F P := by
    have hf : (fun n ω => (simpleWalkPath Z n ω - (n : ℝ) * 0) ^ 2 - (n : ℝ) * σ ^ 2) =
        fun n ω => M n ω ^ 2 - σ ^ 2 * n := by
      funext n ω; simp only [M, mul_zero, sub_zero]; ring
    simp only at hsq
    rw [hf] at hsq
    exact hsq
  refine ⟨hMM, hQ, fun n => ?_⟩
  have hL2 : ∀ n, MemLp (M n) 2 P := fun n => memLp_finsetSum _ fun k _ => h2 k
  have hb := (doobDecomposition_source_bracket F M hMM hL2).1 n
  have hM0 : ∀ ω, M 0 ω = 0 := fun ω => by simp [M]
  have hu := doobPredictableComponent_unique F (fun k ω => M k ω ^ 2)
    (fun n ω => M n ω ^ 2 - σ ^ 2 * n) (fun n _ => σ ^ 2 * n)
    (fun n => (hL2 n).integrable_sq) hQ (fun n => stronglyMeasurable_const) (by funext ω; simp)
    (fun n => Eventually.of_forall fun ω => by simp [hM0]) n
  exact hb.trans hu.symm

/-! ## Finite maximum, lines 1484–1487 -/

/-- Lines 1484–1487: if `X_k ∈ Lᵖ` for `0 ≤ k ≤ n` (any `p ∈ [0, ∞]`), then
`max_{k ≤ n} |X_k| ≤ |X_0| + ⋯ + |X_n|` and both belong to `Lᵖ`. -/
theorem source_finite_max_memLp (p : ℝ≥0∞) (X : ℕ → Ω → ℝ) (n : ℕ)
    (h : ∀ k ≤ n, MemLp (X k) p μ) :
    (∀ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => |X k ω|) ≤
      ∑ k ∈ Finset.range (n + 1), |X k ω|) ∧
    MemLp (fun ω => ∑ k ∈ Finset.range (n + 1), |X k ω|) p μ ∧
    MemLp (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |X k ω|)) p μ := by
  have hle : ∀ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => |X k ω|) ≤
      ∑ k ∈ Finset.range (n + 1), |X k ω| := fun ω =>
    Finset.sup'_le _ _ fun k hk => Finset.single_le_sum (fun j _ => abs_nonneg (X j ω)) hk
  have hsum : MemLp (fun ω => ∑ k ∈ Finset.range (n + 1), |X k ω|) p μ :=
    memLp_finsetSum _ fun k hk => (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).abs
  refine ⟨hle, hsum, hsum.of_le ?_ (Eventually.of_forall fun ω => ?_)⟩
  · have hfun : (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |X k ω|)) = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ω => |X k ω|) := by
      funext ω; rw [Finset.sup'_apply]
    rw [hfun]
    exact Finset.sup'_induction _ _
      (fun f (hf : AEStronglyMeasurable f μ) g (hg : AEStronglyMeasurable g μ) => hf.sup hg)
      fun k hk => continuous_abs.comp_aestronglyMeasurable
        (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).aestronglyMeasurable
  · have h0 : 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => |X k ω|) :=
      (abs_nonneg (X 0 ω)).trans (Finset.le_sup' (fun k => |X k ω|) (by simp))
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)]
    exact hle ω

end ProSto.Martingales
