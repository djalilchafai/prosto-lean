import ProSto.Martingales.SourceBracketFootnoteItoIsometry
import ProSto.Martingales.DoobBracketCompensatedSquareMartingale
import ProSto.Martingales.L2BoundedSourceConvergence
import ProSto.Martingales.DoobBracketL2BoundedEquivalence

/-!
# Partiel 2025/2026, exercise 2: Itô isometry for the discrete stochastic integral

Source: `partiel-prosto-2025-2026.tex`, statement lines 156–191 and solution
lines 479–510.

Standing hypotheses of the exercise: `(M_n)` is a square-integrable martingale
for a filtration `ℱ` on the original probability space, and `(H_n)` is a
bounded predictable process. Predictability is encoded as `H (k+1)` being
`ℱ k`-strongly measurable for every `k` (the value `H 0` never enters
`H·M`, so no hypothesis is put on it), boundedness as `|H k ω| ≤ C` for all
`k, ω`. The stochastic integral is the course's `discreteTransform`:
`(H·M)_n = ∑_{k=1}^n H_k (M_k - M_{k-1})`, `(H·M)_0 = 0`; `⟨M⟩` is the
predictable (oblique) bracket `obliqueBracket`, with
`Δ⟨M⟩_{k+1} = E((M_{k+1}-M_k)² | ℱ_k)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem partiel2526_transform_increment (H M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    discreteTransform H M (k + 1) ω - discreteTransform H M k ω =
      H (k + 1) ω * (M (k + 1) ω - M k ω) :=
  (source_discrete_transform_formula (H := H) (X := M)).2.2 k ω

theorem partiel2526_transform_zero (H M : ℕ → Ω → ℝ) :
    discreteTransform H M 0 = 0 := by
  funext ω; simp [discreteTransform]

theorem partiel2526_term_memLp (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hB : ∃ C, ∀ k ω, |H k ω| ≤ C)
    (k : ℕ) : MemLp (fun ω => H (k + 1) ω * (M (k + 1) ω - M k ω)) 2 μ := by
  obtain ⟨C, hC⟩ := hB
  have hd : MemLp (fun ω => M (k + 1) ω - M k ω) 2 μ := (hL2 (k + 1)).sub (hL2 k)
  refine MemLp.of_le_mul (c := C) hd
    ((((hH k).mono (ℱ.le k)).aestronglyMeasurable).mul hd.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs (H (k + 1) ω)]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

theorem partiel2526_condExp_increment_zero [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (k : ℕ) :
    μ[fun ω => M (k + 1) ω - M k ω | ℱ k] =ᵐ[μ] 0 := by
  have hc : μ[M k | ℱ k] = M k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)
  have hfun : (fun ω => M (k + 1) ω - M k ω) = M (k + 1) - M k := rfl
  rw [hfun]
  filter_upwards [condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k),
    hM.condExp_ae_eq (Nat.le_succ k)] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, hc, Pi.zero_apply, sub_self]

theorem partiel2526_martingale_of_ae {ℱ : Filtration ℕ mΩ} {f g : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) (hg : StronglyAdapted ℱ g) (hfg : ∀ n, g n =ᵐ[μ] f n) :
    Martingale g ℱ μ :=
  ⟨hg, fun i j hij => (condExp_congr_ae (hfg j)).trans ((hf.2 i j hij).trans (hfg i).symm)⟩

theorem partiel2526_transform_stronglyMeasurable (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hMa : StronglyAdapted ℱ M) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (n : ℕ) :
    StronglyMeasurable[ℱ n] (discreteTransform H M n) := by
  have hS : discreteTransform H M n =
      ∑ k ∈ Finset.range n, fun ω => H (k + 1) ω * (M (k + 1) ω - M k ω) := by
    funext ω
    rw [sourceFootnote_discreteTransform_eq_range, Finset.sum_apply]
  rw [hS]
  refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
  have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
  exact ((hH k).mono (ℱ.mono (Nat.le_of_succ_le hkn))).mul
    (((hMa (k + 1)).mono (ℱ.mono hkn)).sub ((hMa k).mono (ℱ.mono (Nat.le_of_succ_le hkn))))

/-- Question 1 (line 166) and its solution (lines 482–488): `H·M` is a
square-integrable martingale; each `(H·M)_n` is in `L²`, and
`E(Δ(H·M)_{k+1} | ℱ_k) = H_{k+1} E(ΔM_{k+1} | ℱ_k) = 0`. -/
theorem source_partiel2526_ito_transform_martingale [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hB : ∃ C, ∀ k ω, |H k ω| ≤ C) :
    Martingale (discreteTransform H M) ℱ μ ∧
    (∀ n, MemLp (discreteTransform H M n) 2 μ) ∧
    (∀ k, MemLp (fun ω => H (k + 1) ω * (M (k + 1) ω - M k ω)) 2 μ) ∧
    ∀ k, μ[fun ω => discreteTransform H M (k + 1) ω - discreteTransform H M k ω | ℱ k]
        =ᵐ[μ] H (k + 1) * μ[fun ω => M (k + 1) ω - M k ω | ℱ k] ∧
      μ[fun ω => discreteTransform H M (k + 1) ω - discreteTransform H M k ω | ℱ k]
        =ᵐ[μ] 0 := by
  have hterm := partiel2526_term_memLp ℱ M hL2 H hH hB
  have hSL : ∀ n, MemLp (discreteTransform H M n) 2 μ :=
    (source_ito_isometry_either_bracket ℱ M hM hL2 H hH hterm).1
  have hinc : ∀ k, μ[fun ω => discreteTransform H M (k + 1) ω - discreteTransform H M k ω | ℱ k]
      =ᵐ[μ] H (k + 1) * μ[fun ω => M (k + 1) ω - M k ω | ℱ k] := fun k => by
    have hfun : (fun ω => discreteTransform H M (k + 1) ω - discreteTransform H M k ω) =
        H (k + 1) * fun ω => M (k + 1) ω - M k ω := by
      funext ω; rw [partiel2526_transform_increment]; rfl
    rw [hfun]
    exact condExp_mul_of_stronglyMeasurable_left (hH k)
      ((hterm k).integrable one_le_two) ((hM.integrable (k + 1)).sub (hM.integrable k))
  have hzero : ∀ k, μ[fun ω => discreteTransform H M (k + 1) ω - discreteTransform H M k ω | ℱ k]
      =ᵐ[μ] 0 := fun k => by
    filter_upwards [hinc k, partiel2526_condExp_increment_zero ℱ M hM k] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  refine ⟨?_, hSL, hterm, fun k => ⟨hinc k, hzero k⟩⟩
  refine martingale_of_condExp_sub_eq_zero_nat
    (fun n => partiel2526_transform_stronglyMeasurable ℱ M hM.stronglyAdapted H hH n)
    (fun n => (hSL n).integrable one_le_two) fun i => ?_
  exact hzero i

/-- The integrand `H²·⟨M⟩` written with the one-step bracket increments. -/
theorem partiel2526_weighted_bracket_eq_range (ℱ : Filtration ℕ mΩ) (M H : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n ω =
      ∑ k ∈ Finset.range n, H (k + 1) ω ^ 2 * obliqueBracketIncrement ℱ μ M k ω := by
  rw [sourceFootnote_discreteTransform_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sourceFootnote_obliqueBracket_increment]

/-- Question 2 (lines 167–176) and its solution (lines 489–500):
`⟨H·M⟩ = H²·⟨M⟩`, i.e. `(H·M)² - H²·⟨M⟩` is a martingale, and
`E((H·M)_n²) = E((H²·⟨M⟩)_n)` (every `(H²·⟨M⟩)_n` is integrable). The second
component is the solution's one-step chain `Δ⟨H·M⟩_{k+1} = H_{k+1}² Δ⟨M⟩_{k+1}`
summed. -/
theorem source_partiel2526_ito_bracket [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hB : ∃ C, ∀ k ω, |H k ω| ≤ C) :
    (∀ n, Integrable (discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n) μ) ∧
    (∀ n, obliqueBracket ℱ μ (discreteTransform H M) n =ᵐ[μ]
      discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n) ∧
    Martingale (fun n ω => discreteTransform H M n ω ^ 2 -
      discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n ω) ℱ μ ∧
    ∀ n, ∫ ω, discreteTransform H M n ω ^ 2 ∂μ =
      ∫ ω, discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n ω ∂μ := by
  obtain ⟨hXm, hXL2, hterm, -⟩ := source_partiel2526_ito_transform_martingale ℱ M hM hL2 H hH hB
  obtain ⟨-, -, hOi, -, hEq⟩ := source_ito_isometry_either_bracket ℱ M hM hL2 H hH hterm
  set X := discreteTransform H M with hXdef
  set B := discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) with hBdef
  -- one-step identity
  have hstep : ∀ k, obliqueBracketIncrement ℱ μ X k =ᵐ[μ]
      fun ω => H (k + 1) ω ^ 2 * obliqueBracketIncrement ℱ μ M k ω := fun k => by
    have hfun : (fun ω => (X (k + 1) ω - X k ω) ^ 2) =
        (fun ω => H (k + 1) ω ^ 2) * fun ω => (M (k + 1) ω - M k ω) ^ 2 := by
      funext ω
      simp only [Pi.mul_apply, hXdef]
      rw [partiel2526_transform_increment]; ring
    have h := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := ℱ k)
      (f := fun ω => H (k + 1) ω ^ 2) (g := fun ω => (M (k + 1) ω - M k ω) ^ 2) ((hH k).pow 2)
      (by
        refine (hterm k).integrable_sq.congr (ae_of_all _ fun ω => ?_)
        simp only [Pi.mul_apply]; ring)
      ((hL2 (k + 1)).sub (hL2 k)).integrable_sq
    unfold obliqueBracketIncrement
    rw [hfun]
    exact h
  have hbr : ∀ n, obliqueBracket ℱ μ X n =ᵐ[μ] B n := fun n => by
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    rw [hBdef, partiel2526_weighted_bracket_eq_range]
    simp only [obliqueBracket, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => hω k
  refine ⟨hOi, hbr, ?_, fun n => (hEq n).1.trans (hEq n).2⟩
  have hQ := martingale_obliqueBracketCompensatedSquare ℱ X hXm hXL2
  refine partiel2526_martingale_of_ae hQ ?_ fun n => ?_
  · intro n
    have hBm : StronglyMeasurable[ℱ n] (B n) := by
      have : B n = ∑ k ∈ Finset.range n,
          fun ω => H (k + 1) ω ^ 2 * obliqueBracketIncrement ℱ μ M k ω := by
        funext ω; rw [Finset.sum_apply, hBdef, partiel2526_weighted_bracket_eq_range]
      rw [this]
      refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      exact (((hH k).pow 2).mono (ℱ.mono (Nat.le_of_succ_le hkn))).mul
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_succ_le hkn)))
    exact ((partiel2526_transform_stronglyMeasurable ℱ M hM.stronglyAdapted H hH n).pow 2).sub hBm
  · filter_upwards [hbr n] with ω hω
    rw [hXdef] at hω
    simp only [obliqueBracketCompensatedSquare, hXdef, hω, partiel2526_transform_zero,
      Pi.zero_apply]
    ring

/-- Question 3 (lines 177–188) and its solution (lines 501–507): if
`E ∑_{k≥1} H_k² Δ⟨M⟩_k < ∞` then `(H·M)_n` converges almost surely and in `L²`
to a square-integrable `(H·M)_∞`, `E((H²·⟨M⟩)_n) → E ∑_{k≥1} H_k² Δ⟨M⟩_k`
(monotone convergence), `E((H·M)_n²) → E((H·M)_∞²)`, and
`E((H·M)_∞²) = E ∑_{k≥1} H_k² Δ⟨M⟩_k`. The expectation of the series is a
lower Lebesgue integral of nonnegative terms (`Δ⟨M⟩_k ≥ 0` almost surely),
so `ENNReal.ofReal` changes nothing almost surely. -/
theorem source_partiel2526_ito_infinite_horizon [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hB : ∃ C, ∀ k ω, |H k ω| ≤ C)
    (hfin : ∫⁻ ω, ∑' k, ENNReal.ofReal (H (k + 1) ω ^ 2 *
      (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) ∂μ < ∞) :
    ∃ L : Ω → ℝ, MemLp L 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => discreteTransform H M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (discreteTransform H M n - L) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, discreteTransform (fun k ω => H k ω ^ 2)
          (obliqueBracket ℱ μ M) n ω ∂μ) atTop
        (𝓝 (∫⁻ ω, ∑' k, ENNReal.ofReal (H (k + 1) ω ^ 2 *
          (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) ∂μ).toReal) ∧
      Tendsto (fun n => ∫ ω, discreteTransform H M n ω ^ 2 ∂μ) atTop
        (𝓝 (∫ ω, L ω ^ 2 ∂μ)) ∧
      ∫ ω, L ω ^ 2 ∂μ = (∫⁻ ω, ∑' k, ENNReal.ofReal (H (k + 1) ω ^ 2 *
          (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) ∂μ).toReal := by
  obtain ⟨hBi, -, -, hEq⟩ := source_partiel2526_ito_bracket ℱ M hM hL2 H hH hB
  obtain ⟨hXm, hXL2, hterm, -⟩ := source_partiel2526_ito_transform_martingale ℱ M hM hL2 H hH hB
  set I := ∫⁻ ω, ∑' k, ENNReal.ofReal (H (k + 1) ω ^ 2 *
      (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) ∂μ with hIdef
  set t : ℕ → Ω → ℝ := fun k ω => H (k + 1) ω ^ 2 * obliqueBracketIncrement ℱ μ M k ω
    with htdef
  have htfun : ∀ k ω, H (k + 1) ω ^ 2 *
      (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω) = t k ω := fun k ω => by
    rw [sourceFootnote_obliqueBracket_increment]
  simp only [htfun] at hIdef
  have htint : ∀ k, Integrable (t k) μ := fun k => by
    have h := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := ℱ k)
      (f := fun ω => H (k + 1) ω ^ 2) (g := fun ω => (M (k + 1) ω - M k ω) ^ 2) ((hH k).pow 2)
      (by
        refine (hterm k).integrable_sq.congr (ae_of_all _ fun ω => ?_)
        simp only [Pi.mul_apply]; ring)
      ((hL2 (k + 1)).sub (hL2 k)).integrable_sq
    exact integrable_condExp.congr h
  have htnn : ∀ k, 0 ≤ᵐ[μ] t k := fun k => by
    have h := condExp_nonneg (μ := μ) (m := ℱ k)
      (f := fun ω => (M (k + 1) ω - M k ω) ^ 2) (ae_of_all _ fun ω => sq_nonneg _)
    filter_upwards [h] with ω hω
    exact mul_nonneg (sq_nonneg _) hω
  have htmeas : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (t k ω)) μ := fun k =>
    ENNReal.measurable_ofReal.comp_aemeasurable (htint k).1.aemeasurable
  -- the partial expectations
  set s : ℕ → ℝ := fun n => ∫ ω, discreteTransform (fun k ω => H k ω ^ 2)
    (obliqueBracket ℱ μ M) n ω ∂μ with hsdef
  have hs : ∀ n, s n = ∑ k ∈ Finset.range n, ∫ ω, t k ω ∂μ := fun n => by
    simp only [hsdef, partiel2526_weighted_bracket_eq_range]
    rw [integral_finsetSum _ fun k _ => htint k]
  have hofs : ∀ n, ENNReal.ofReal (s n) =
      ∑ k ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (t k ω) ∂μ := fun n => by
    rw [hs, ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg_of_ae (htnn k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ofReal_integral_eq_lintegral_ofReal (htint k) (htnn k)
  have hI : I = ∑' k, ∫⁻ ω, ENNReal.ofReal (t k ω) ∂μ := by
    rw [hIdef, lintegral_tsum htmeas]
  have hItop : I ≠ ⊤ := hfin.ne
  have hsnn : ∀ n, 0 ≤ s n := fun n => by
    rw [hs]; exact Finset.sum_nonneg fun k _ => integral_nonneg_of_ae (htnn k)
  have hsle : ∀ n, s n ≤ I.toReal := fun n => by
    have h : ENNReal.ofReal (s n) ≤ I := by
      rw [hofs, hI]; exact ENNReal.sum_le_tsum _
    exact (ENNReal.ofReal_le_iff_le_toReal hItop).mp h
  have hslim : Tendsto s atTop (𝓝 I.toReal) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (s n)) atTop (𝓝 I) := by
      simp only [hofs, hI]; exact ENNReal.tendsto_nat_tsum _
    have h2 := (ENNReal.tendsto_toReal hItop).comp h1
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hsnn n)]
  -- uniform L² bound and martingale convergence
  have hbound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (discreteTransform H M n ω ^ 2) ∂μ) < ⊤ := by
    apply (secondMomentSup_lt_top_iff_uniformBound _ hXL2).2
    exact ⟨I.toReal, fun n => by rw [hEq n]; exact hsle n⟩
  obtain ⟨L, hL, hAE, h2, -, -, hsecond⟩ :=
    l2Bounded_martingale_source_convergence ℱ (discreteTransform H M) hXm hbound
  have hval : ∫ ω, L ω ^ 2 ∂μ = I.toReal := by
    apply tendsto_nhds_unique hsecond
    exact hslim.congr fun n => (hEq n).symm
  exact ⟨L, hL, hAE, h2, hslim, hsecond, hval⟩

/-- The census normalization `actual-discrete-Ito-isometry` (lines 156–190):
the three answers together. -/
theorem source_partiel2526_ito_isometry_full [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hB : ∃ C, ∀ k ω, |H k ω| ≤ C) :
    (Martingale (discreteTransform H M) ℱ μ ∧ ∀ n, MemLp (discreteTransform H M n) 2 μ) ∧
    (∀ n, obliqueBracket ℱ μ (discreteTransform H M) n =ᵐ[μ]
      discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n) ∧
    Martingale (fun n ω => discreteTransform H M n ω ^ 2 -
      discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n ω) ℱ μ ∧
    (∀ n, Integrable (discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n) μ ∧
      ∫ ω, discreteTransform H M n ω ^ 2 ∂μ =
        ∫ ω, discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n ω ∂μ) ∧
    ((∫⁻ ω, ∑' k, ENNReal.ofReal (H (k + 1) ω ^ 2 *
      (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) ∂μ < ∞) →
      ∃ L : Ω → ℝ, MemLp L 2 μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n => discreteTransform H M n ω) atTop (𝓝 (L ω))) ∧
        Tendsto (fun n => eLpNorm (discreteTransform H M n - L) 2 μ) atTop (𝓝 0) ∧
        ∫ ω, L ω ^ 2 ∂μ = (∫⁻ ω, ∑' k, ENNReal.ofReal (H (k + 1) ω ^ 2 *
          (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) ∂μ).toReal) := by
  obtain ⟨h1, h2, -, -⟩ := source_partiel2526_ito_transform_martingale ℱ M hM hL2 H hH hB
  obtain ⟨hi, hbr, hmart, heq⟩ := source_partiel2526_ito_bracket ℱ M hM hL2 H hH hB
  refine ⟨⟨h1, h2⟩, hbr, hmart, fun n => ⟨hi n, heq n⟩, fun hfin => ?_⟩
  obtain ⟨L, hL, hAE, hL2c, -, -, hval⟩ :=
    source_partiel2526_ito_infinite_horizon ℱ M hM hL2 H hH hB hfin
  exact ⟨L, hL, hAE, hL2c, hval⟩

end ProSto.Martingales
