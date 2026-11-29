import ProSto.Martingales.SourceDoobDecompositionStatement

/-!
# Proof of the Doob decomposition theorem, step by step

Source: `ch-martingales.tex:1438–1482` (proof of theorem `doobdecomp`). The
commented existence paragraph (lines 1450–1460) and the commented expansion
line 1474 are not used. Indices `n-1, n` of the source are written `k, k+1`.
All identities between conditional expectations hold almost surely.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Lines 1439–1441: the proposed decomposition has the announced properties
(see `source_doob_decomposition_i`); for any decomposition `X = X₀ + M + A`
with `M` a martingale, `A = X - X₀ - M` is integrable. -/
theorem source_doob_uniqueness_integrable (X M A : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) μ) (hM : ∀ n, Integrable (M n) μ)
    (hd : ∀ n, X n =ᵐ[μ] fun ω => X 0 ω + M n ω + A n ω) (n : ℕ) :
    Integrable (A n) μ := by
  refine (((hi n).sub (hi 0)).sub (hM n)).congr ?_
  filter_upwards [hd n] with ω h
  simp only [Pi.sub_apply]; rw [h]; ring

/-- Lines 1442–1446: for a decomposition `X = X₀ + M + A` with `M` a
martingale and `A` predictable, `A₀ = 0`,
`E(X_{k+1} - X_k | ℱ_k) = A_{k+1} - A_k + E(M_{k+1} - M_k | ℱ_k) = A_{k+1} - A_k`. -/
theorem source_doob_uniqueness_step [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X M A : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (X n) μ) (hM : Martingale M ℱ μ)
    (hp : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) (h0 : A 0 = 0)
    (hd : ∀ n, X n =ᵐ[μ] fun ω => X 0 ω + M n ω + A n ω) (k : ℕ) :
    μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] =ᵐ[μ]
      (fun ω => A (k + 1) ω - A k ω + μ[(fun ω => M (k + 1) ω - M k ω) | ℱ k] ω) ∧
    μ[(fun ω => M (k + 1) ω - M k ω) | ℱ k] =ᵐ[μ] 0 ∧
    μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] =ᵐ[μ] (fun ω => A (k + 1) ω - A k ω) := by
  have hAi := source_doob_uniqueness_integrable X M A hi hM.integrable hd
  have hAk : StronglyMeasurable[ℱ k] (A k) := by
    cases k with
    | zero => rw [h0]; exact stronglyMeasurable_zero
    | succ j => exact (hp j).mono (ℱ.mono (Nat.le_succ j))
  have hdA : StronglyMeasurable[ℱ k] (fun ω => A (k + 1) ω - A k ω) := (hp k).sub hAk
  have hdAi : Integrable (fun ω => A (k + 1) ω - A k ω) μ := (hAi (k + 1)).sub (hAi k)
  have hdMi : Integrable (fun ω => M (k + 1) ω - M k ω) μ :=
    (hM.integrable (k + 1)).sub (hM.integrable k)
  have hsplit : (fun ω => X (k + 1) ω - X k ω) =ᵐ[μ]
      (fun ω => A (k + 1) ω - A k ω) + (fun ω => M (k + 1) ω - M k ω) := by
    filter_upwards [hd (k + 1), hd k] with ω h1 h2
    simp only [Pi.add_apply]; rw [h1, h2]; ring
  have hcA : μ[(fun ω => A (k + 1) ω - A k ω) | ℱ k] = fun ω => A (k + 1) ω - A k ω :=
    condExp_of_stronglyMeasurable (ℱ.le k) hdA hdAi
  have hfirst : μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] =ᵐ[μ]
      (fun ω => A (k + 1) ω - A k ω + μ[(fun ω => M (k + 1) ω - M k ω) | ℱ k] ω) := by
    refine (condExp_congr_ae hsplit).trans ((condExp_add hdAi hdMi (ℱ k)).trans ?_)
    rw [hcA]
    exact Filter.EventuallyEq.rfl
  have hM0 : μ[(fun ω => M (k + 1) ω - M k ω) | ℱ k] =ᵐ[μ] 0 := by
    have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k) (μ := μ)
    have hk : μ[M k | ℱ k] = M k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
    filter_upwards [hsub, hM.condExp_ae_eq (Nat.le_succ k)] with ω h1 h2
    change μ[M (k + 1) - M k | ℱ k] ω = 0
    rw [h1, Pi.sub_apply, h2, hk, sub_self]
  refine ⟨hfirst, hM0, ?_⟩
  filter_upwards [hfirst, hM0] with ω h1 h2
  rw [h1, h2]; simp

/-- Lines 1447–1449: as `A₀ = 0`, `Aₙ = ∑_{k=1}^n E(X_k - X_{k-1} | ℱ_{k-1})`,
which also fixes `Mₙ = Xₙ - X₀ - Aₙ` (almost surely). -/
theorem source_doob_uniqueness_conclusion [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X M A : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (X n) μ) (ha : ∀ n, StronglyMeasurable[ℱ n] (X n))
    (hM : Martingale M ℱ μ)
    (hp : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) (h0 : A 0 = 0)
    (hd : ∀ n, X n =ᵐ[μ] fun ω => X 0 ω + M n ω + A n ω) (n : ℕ) :
    A n =ᵐ[μ] ∑ k ∈ Finset.Icc 1 n, μ[(fun ω => X k ω - X (k - 1) ω) | ℱ (k - 1)] ∧
    M n =ᵐ[μ] fun ω => X n ω - X 0 ω -
      (∑ k ∈ Finset.Icc 1 n, μ[(fun ω => X k ω - X (k - 1) ω) | ℱ (k - 1)]) ω := by
  obtain ⟨hA, hMM⟩ := (source_doob_decomposition_i ℱ X hi ha).2.2.2.2.2.2.2.2.2 M A hM hp h0 hd n
  rw [source_doob_compensator_formula] at hA
  refine ⟨hA, hMM.trans (Eventually.of_forall fun ω => ?_)⟩
  simp only [doobExistenceMartingalePart, source_doob_compensator_formula]

/-- Lines 1462–1470: for a submartingale, with `A`, `M` the Doob parts,
`A_{k+1} - A_k = E(A_{k+1} - A_k | ℱ_k)
 = E(X_{k+1} - X_k | ℱ_k) - E(M_{k+1} - M_k | ℱ_k) = E(X_{k+1} - X_k | ℱ_k) ≥ 0` a.s. -/
theorem source_doob_submartingale_increment [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) (k : ℕ) :
    let A := doobExistencePredictablePart ℱ μ X
    let M := doobExistenceMartingalePart ℱ μ X
    (fun ω => A (k + 1) ω - A k ω) = μ[(fun ω => A (k + 1) ω - A k ω) | ℱ k] ∧
    μ[(fun ω => A (k + 1) ω - A k ω) | ℱ k] =ᵐ[μ]
      μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] - μ[(fun ω => M (k + 1) ω - M k ω) | ℱ k] ∧
    μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] - μ[(fun ω => M (k + 1) ω - M k ω) | ℱ k] =ᵐ[μ]
      μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] ∧
    0 ≤ᵐ[μ] μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] := by
  intro A M
  have hi := hX.integrable
  have ha : ∀ n, StronglyMeasurable[ℱ n] (X n) := hX.stronglyMeasurable
  obtain ⟨_, _, hA0, _, hAi, hAp, hM, hdec, _, _⟩ := source_doob_decomposition_i ℱ X hi ha
  have hAk : StronglyMeasurable[ℱ k] (A k) := by
    cases k with
    | zero => change StronglyMeasurable[ℱ 0] (doobExistencePredictablePart ℱ μ X 0)
              rw [hA0]; exact stronglyMeasurable_zero
    | succ j => exact (hAp j).mono (ℱ.mono (Nat.le_succ j))
  have hstep := source_doob_uniqueness_step ℱ X M A hi hM hAp hA0
    (fun n => Eventually.of_forall fun ω => by
      show X n ω = X 0 ω + M n ω + A n ω; linarith [hdec n ω]) k
  have hdXi : Integrable (fun ω => X (k + 1) ω - X k ω) μ := (hi (k + 1)).sub (hi k)
  have hdMi : Integrable (fun ω => M (k + 1) ω - M k ω) μ :=
    (hM.integrable (k + 1)).sub (hM.integrable k)
  have hdiff : (fun ω => A (k + 1) ω - A k ω) =
      (fun ω => X (k + 1) ω - X k ω) - (fun ω => M (k + 1) ω - M k ω) := by
    funext ω; simp only [Pi.sub_apply, M, doobExistenceMartingalePart]; ring
  refine ⟨(condExp_of_stronglyMeasurable (ℱ.le k) ((hAp k).sub hAk)
      ((hAi (k + 1)).sub (hAi k))).symm, ?_, ?_, ?_⟩
  · rw [hdiff]; exact condExp_sub hdXi hdMi (ℱ k)
  · filter_upwards [hstep.2.1] with ω h
    simp [h]
  · have hsub := condExp_sub (hi (k + 1)) (hi k) (ℱ k) (μ := μ)
    have hk : μ[X k | ℱ k] = X k := condExp_of_stronglyMeasurable (ℱ.le k) (ha k) (hi k)
    filter_upwards [hsub, hX.2.1 k (k + 1) (Nat.le_succ k)] with ω h1 h2
    change 0 ≤ μ[X (k + 1) - X k | ℱ k] ω
    rw [h1, Pi.sub_apply, hk]
    exact sub_nonneg.mpr h2

/-- Lines 1471–1476: `E((M_{k+1} - M_k)² | ℱ_k)
 = E(M_{k+1}² | ℱ_k) - 2 M_k E(M_{k+1} | ℱ_k) + M_k² = E(M_{k+1}² - M_k² | ℱ_k)`. -/
theorem source_bracket_increment_expansion [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (k : ℕ) :
    μ[(fun ω => (M (k + 1) ω - M k ω) ^ 2) | ℱ k] =ᵐ[μ]
      (fun ω => μ[(fun ω => M (k + 1) ω ^ 2) | ℱ k] ω -
        2 * M k ω * μ[M (k + 1) | ℱ k] ω + M k ω ^ 2) ∧
    (fun ω => μ[(fun ω => M (k + 1) ω ^ 2) | ℱ k] ω -
        2 * M k ω * μ[M (k + 1) | ℱ k] ω + M k ω ^ 2) =ᵐ[μ]
      μ[(fun ω => M (k + 1) ω ^ 2 - M k ω ^ 2) | ℱ k] := by
  set X : Ω → ℝ := M (k + 1)
  set Y : Ω → ℝ := M k
  have hXsq : Integrable (fun ω => X ω ^ 2) μ := (hL2 (k + 1)).integrable_sq
  have hYsq : Integrable (fun ω => Y ω ^ 2) μ := (hL2 k).integrable_sq
  have hXY : Integrable (Y * X) μ := (hL2 k).integrable_mul (hL2 (k + 1))
  have hYm : StronglyMeasurable[ℱ k] Y := hM.stronglyMeasurable k
  have hY2m : StronglyMeasurable[ℱ k] (fun ω => Y ω ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable hYm
  have hcY2 : μ[(fun ω => Y ω ^ 2) | ℱ k] = fun ω => Y ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k) hY2m hYsq
  have hpull : μ[Y * X | ℱ k] =ᵐ[μ] Y * μ[X | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left hYm hXY (hM.integrable (k + 1))
  have hlin : μ[(fun ω => X ω ^ 2) - (2 : ℝ) • (Y * X) + (fun ω => Y ω ^ 2) | ℱ k] =ᵐ[μ]
      μ[(fun ω => X ω ^ 2) | ℱ k] - (2 : ℝ) • μ[Y * X | ℱ k] + μ[(fun ω => Y ω ^ 2) | ℱ k] := by
    refine (condExp_add (hXsq.sub (hXY.smul (2 : ℝ))) hYsq (ℱ k)).trans ?_
    filter_upwards [condExp_sub hXsq (hXY.smul (2 : ℝ)) (ℱ k) (μ := μ),
      condExp_smul (2 : ℝ) (Y * X) (ℱ k) (μ := μ)] with ω h1 h2
    simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
    rw [h1, h2]
  have hfirst : μ[(fun ω => (X ω - Y ω) ^ 2) | ℱ k] =ᵐ[μ]
      (fun ω => μ[(fun ω => X ω ^ 2) | ℱ k] ω - 2 * Y ω * μ[X | ℱ k] ω + Y ω ^ 2) := by
    have heq : (fun ω => (X ω - Y ω) ^ 2) =
        (fun ω => X ω ^ 2) - (2 : ℝ) • (Y * X) + (fun ω => Y ω ^ 2) := by
      funext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [heq]
    filter_upwards [hlin, hpull] with ω h1 h2
    rw [h1]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.mul_apply, hcY2]
    ring
  refine ⟨hfirst, ?_⟩
  exact hfirst.symm.trans (obliqueBracketIncrement_eq_condExp_square_sub ℱ M hM hL2 k)

/-- Lines 1478–1481: `⟨M⟩₀ = 0`, `⟨M⟩ₙ ↗ ⟨M⟩_∞` a.s. in `[0,∞]`, and in
`[0,∞]`, `E(Mₙ²) = E(⟨M⟩ₙ) + E(M₀²)` increases to `E(⟨M⟩_∞) + E(M₀²)`. -/
theorem source_bracket_second_moment_limit [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    obliqueBracket ℱ μ M 0 = 0 ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => obliqueBracket ℱ μ M n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) atTop
        (𝓝 (obliqueBracketInfinity (μ := μ) ℱ M ω))) ∧
    (∀ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (obliqueBracket ℱ μ M n ω) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ) ∧
    Monotone (fun n => ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) ∧
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) atTop
      (𝓝 ((∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ M ω ∂μ) +
        ∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ)) := by
  have hmono := obliqueBracket_increasing_and_nonneg_ae (μ := μ) ℱ M
  have htend := obliqueBracketENNReal_tendsto_infinity_ae (μ := μ) ℱ M
  have hBi : ∀ n, Integrable (obliqueBracket ℱ μ M n) μ := fun n => by
    unfold obliqueBracket
    exact integrable_finsetSum' _ fun k _ => integrable_condExp
  have hid : ∀ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (obliqueBracket ℱ μ M n ω) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ := fun n => by
    have hB0 : 0 ≤ᵐ[μ] obliqueBracket ℱ μ M n := hmono.mono fun ω h => h.2 n
    have hsq : ∀ j, 0 ≤ᵐ[μ] fun ω => M j ω ^ 2 := fun j =>
      Eventually.of_forall fun ω => sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hL2 n).integrable_sq (hsq n),
      ← ofReal_integral_eq_lintegral_ofReal (hBi n) hB0,
      ← ofReal_integral_eq_lintegral_ofReal (hL2 0).integrable_sq (hsq 0),
      ← ENNReal.ofReal_add (integral_nonneg_of_ae hB0) (integral_nonneg_of_ae (hsq 0)),
      integral_obliqueBracket_eq_secondMoment_sub ℱ M hM hL2 n, sub_add_cancel]
  have hmct : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (obliqueBracket ℱ μ M n ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ M ω ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ENNReal.measurable_ofReal.comp_aemeasurable
        (measurable_obliqueBracket ℱ M n).aemeasurable)
      (hmono.mono fun ω h => fun a b hab => ENNReal.ofReal_le_ofReal (h.1 hab)) htend
  refine ⟨by simp [obliqueBracket], ?_, hid, fun a b hab => ?_, ?_⟩
  · filter_upwards [hmono, htend] with ω h1 h2
    exact ⟨h1.1, h2⟩
  · dsimp only
    rw [hid a, hid b]
    exact add_le_add_left
      (lintegral_mono_ae (hmono.mono fun ω h => ENNReal.ofReal_le_ofReal (h.1 hab))) _
  · have hfun : (fun n => ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) = fun n =>
        ∫⁻ ω, ENNReal.ofReal (obliqueBracket ℱ μ M n ω) ∂μ +
          ∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ := funext hid
    rw [hfun]
    exact hmct.add tendsto_const_nhds

end ProSto.Martingales
