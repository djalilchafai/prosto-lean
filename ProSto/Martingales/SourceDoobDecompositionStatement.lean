import ProSto.Martingales.DoobDecompositionSource
import ProSto.Martingales.SquareSubmartingale

/-!
# Theorem “Décomposition de Doob, compensateur, processus croissant”

Source: `ch-martingales.tex:1346–1387` (theorem `doobdecomp` and the remark
after it) and lines 1398–1403. The compensator is the original sum
`Aₙ = ∑_{k=1}^n E(X_k - X_{k-1} | ℱ_{k-1})` (proved equal to the accepted
`doobExistencePredictablePart`), the martingale part is `Mₙ = Xₙ - X₀ - Aₙ`.
“Prévisible” is `A_{n+1}` being `ℱₙ`-measurable. `A_∞` is the supremum in
`[0, ∞]`. `⟨M⟩` is the original conditional-square sum. Commented lines
1389–1391 and 1405–1408 are not used.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The source sum `∑_{k=1}^n E(X_k - X_{k-1} | ℱ_{k-1})` is the accepted
compensator. -/
theorem source_doob_compensator_formula (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    doobExistencePredictablePart ℱ μ X n =
      ∑ k ∈ Finset.Icc 1 n, μ[(fun ω => X k ω - X (k - 1) ω) | ℱ (k - 1)] := by
  rw [doobExistencePredictablePart, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  rw [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega]

/-- The source formula `⟨M⟩ₙ = ∑_{k=1}^n E((M_k - M_{k-1})² | ℱ_{k-1})`. -/
theorem source_bracket_formula (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (n : ℕ) :
    obliqueBracket ℱ μ M n =
      ∑ k ∈ Finset.Icc 1 n, μ[(fun ω => (M k ω - M (k - 1) ω) ^ 2) | ℱ (k - 1)] := by
  rw [obliqueBracket, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  rw [obliqueBracketIncrement, show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega]

/-- Item (i), lines 1348–1359, and the remark of lines 1383–1387: `M` is a
martingale, `A` is predictable and integrable, `M₀ = A₀ = 0`,
`X - X₀ = M + A`, `X - A` is a martingale, and the decomposition into a
martingale and a predictable process both issued from `0` is unique
(almost surely, the only meaningful sense). -/
theorem source_doob_decomposition_i [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (X n) μ) (ha : ∀ n, StronglyMeasurable[ℱ n] (X n)) :
    let A := doobExistencePredictablePart ℱ μ X
    let M := doobExistenceMartingalePart ℱ μ X
    (∀ n, A n = ∑ k ∈ Finset.Icc 1 n, μ[(fun ω => X k ω - X (k - 1) ω) | ℱ (k - 1)]) ∧
    (∀ n ω, M n ω = X n ω - X 0 ω - A n ω) ∧
    A 0 = 0 ∧ M 0 = 0 ∧ (∀ n, Integrable (A n) μ) ∧
    (∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) ∧ Martingale M ℱ μ ∧
    (∀ n ω, X n ω - X 0 ω = M n ω + A n ω) ∧
    Martingale (fun n ω => X n ω - A n ω) ℱ μ ∧
    (∀ M' A' : ℕ → Ω → ℝ, Martingale M' ℱ μ →
      (∀ n, StronglyMeasurable[ℱ n] (A' (n + 1))) → A' 0 = 0 →
      (∀ n, X n =ᵐ[μ] fun ω => X 0 ω + M' n ω + A' n ω) →
      ∀ n, A' n =ᵐ[μ] A n ∧ M' n =ᵐ[μ] M n) := by
  intro A M
  obtain ⟨hA0, hM0, hAi, hAp, hM, hdec, hcomp, huniq⟩ :=
    doobDecomposition_source_exists_unique ℱ X hi ha
  exact ⟨fun n => source_doob_compensator_formula ℱ X n, fun n ω => rfl, hA0, hM0, hAi, hAp, hM,
    fun n ω => by rw [hdec n ω]; ring, hcomp, huniq⟩

/-- Item (ii), lines 1360–1364: for a submartingale the compensator is
almost surely increasing and nonnegative, and increases in `[0, ∞]` to
`A_∞ := sup_n Aₙ`. -/
theorem source_doob_decomposition_ii [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) :
    ∀ᵐ ω ∂μ,
      Monotone (fun n => doobExistencePredictablePart ℱ μ X n ω) ∧
      (∀ n, 0 ≤ doobExistencePredictablePart ℱ μ X n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (doobExistencePredictablePart ℱ μ X n ω)) atTop
        (𝓝 (⨆ n, ENNReal.ofReal (doobExistencePredictablePart ℱ μ X n ω))) := by
  filter_upwards [doobDecomposition_source_submartingale ℱ X hX] with ω ⟨hm, hn, _⟩
  exact ⟨hm, hn, tendsto_atTop_iSup fun a b hab => ENNReal.ofReal_le_ofReal (hm hab)⟩

/-- Item (iii), lines 1365–1379: for a square-integrable martingale, `M²` is a
submartingale whose compensator is `⟨M⟩` (a.s.), with both source formulas
for `⟨M⟩ₙ`; `⟨M⟩` increases a.s. to `⟨M⟩_∞` in `[0,∞]`;
`E⟨M⟩_∞ = sup_n E(M_n²) - E(M_0²)` in `[0,∞]`; and `M` is bounded in `L²`
iff `⟨M⟩_∞ ∈ L¹`. -/
theorem source_doob_decomposition_iii [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    Submartingale (fun n ω => M n ω ^ 2) ℱ μ ∧
    (∀ n, obliqueBracket ℱ μ M n =
      ∑ k ∈ Finset.Icc 1 n, μ[(fun ω => (M k ω - M (k - 1) ω) ^ 2) | ℱ (k - 1)]) ∧
    (∀ n, obliqueBracket ℱ μ M n =ᵐ[μ]
      ∑ k ∈ Finset.Icc 1 n, μ[(fun ω => M k ω ^ 2 - M (k - 1) ω ^ 2) | ℱ (k - 1)]) ∧
    (∀ n, obliqueBracket ℱ μ M n =ᵐ[μ]
      doobExistencePredictablePart ℱ μ (fun k ω => M k ω ^ 2) n) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => obliqueBracket ℱ μ M n ω) ∧
      (∀ n, 0 ≤ obliqueBracket ℱ μ M n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) atTop
        (𝓝 (obliqueBracketInfinity (μ := μ) ℱ M ω))) ∧
    ((∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ M ω ∂μ) =
      (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) -
        (∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ)) ∧
    (UniformSecondMomentBound μ M ↔
      ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M)) := by
  obtain ⟨hcomp, _, hmono, hint, hL⟩ := doobDecomposition_source_bracket ℱ M hM hL2
  refine ⟨square_of_martingale_is_submartingale μ ℱ M hM hL2,
    fun n => source_bracket_formula ℱ M n, fun n => ?_, hcomp, hmono, hint, hL⟩
  refine (hcomp n).trans (Eventually.of_forall fun ω => ?_)
  rw [source_doob_compensator_formula ℱ (fun k ω => M k ω ^ 2) n]

/-- Lines 1398–1403: in (i) and (ii), `X - A - X₀` is a martingale and
`E(Aₙ) = E(Xₙ) - E(X₀)`; in (iii), `M² - ⟨M⟩ - M₀²` is a martingale and
`E(⟨M⟩ₙ) = E(Mₙ²) - E(M₀²)`. -/
theorem source_doob_compensated_expectations [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) :
    (∀ X : ℕ → Ω → ℝ, (∀ n, Integrable (X n) μ) → (∀ n, StronglyMeasurable[ℱ n] (X n)) →
      Martingale (fun n ω => X n ω - doobExistencePredictablePart ℱ μ X n ω - X 0 ω) ℱ μ ∧
      ∀ n, ∫ ω, doobExistencePredictablePart ℱ μ X n ω ∂μ =
        ∫ ω, X n ω ∂μ - ∫ ω, X 0 ω ∂μ) ∧
    (∀ M : ℕ → Ω → ℝ, Martingale M ℱ μ → (∀ n, MemLp (M n) 2 μ) →
      Martingale (fun n ω => M n ω ^ 2 - obliqueBracket ℱ μ M n ω - M 0 ω ^ 2) ℱ μ ∧
      ∀ n, ∫ ω, obliqueBracket ℱ μ M n ω ∂μ = ∫ ω, M n ω ^ 2 ∂μ - ∫ ω, M 0 ω ^ 2 ∂μ) := by
  refine ⟨fun X hi ha => ?_, fun M hM hL2 =>
    ⟨martingale_obliqueBracketCompensatedSquare ℱ M hM hL2,
      integral_obliqueBracket_eq_secondMoment_sub ℱ M hM hL2⟩⟩
  obtain ⟨_, hM0, hAi, _, hM, hdec, _, _⟩ := doobDecomposition_source_exists_unique ℱ X hi ha
  have heq : (fun n ω => X n ω - doobExistencePredictablePart ℱ μ X n ω - X 0 ω) =
      doobExistenceMartingalePart ℱ μ X := by
    funext n ω; simp only [doobExistenceMartingalePart]; ring
  refine ⟨heq ▸ hM, fun n => ?_⟩
  have hMn : ∫ ω, doobExistenceMartingalePart ℱ μ X n ω ∂μ = 0 := by
    have h := hM.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, hM0] at h
    simpa using h.symm
  have hA : doobExistencePredictablePart ℱ μ X n =
      fun ω => X n ω - X 0 ω - doobExistenceMartingalePart ℱ μ X n ω := by
    funext ω; simp only [doobExistenceMartingalePart]; ring
  rw [hA]
  have h1 := integral_sub ((hi n).sub (hi 0)) (hM.integrable n)
  have h2 := integral_sub (hi n) (hi 0)
  simp only [Pi.sub_apply] at h1 h2
  rw [h1, h2, hMn, sub_zero]

end ProSto.Martingales
