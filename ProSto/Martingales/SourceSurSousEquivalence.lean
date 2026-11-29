import ProSto.Martingales.DoobKrickebergConvergence

/-!
# Equivalence of `doobsurmartpos` and `doobsousmartborL1` (ch-martingales.tex:2059–2072)

The source says that the convergence theorem for positive supermartingales
(`doobsurmartpos`, part (i)) and the convergence theorem for submartingales bounded in
`L¹` (`doobsousmartborL1`, part (i)) "sont équivalents".  Both statements are theorems, so
an equivalence of the two closed statements would be trivially true; the mathematical
content is the pair of reductions, which we prove on an arbitrary *fixed* filtered
probability space `(Ω, ℱ, μ)` without using either convergence theorem:

* `doobsousmartborL1 ⇒ doobsurmartpos`: if `X ≥ 0` is a supermartingale, `-X` is a
  submartingale with `E|-X_n| = E X_n ≤ E X_0`, hence bounded in `L¹`;
* `doobsurmartpos ⇒ doobsousmartborL1`: Krickeberg's decomposition `X = Y - Z` of an
  `L¹`-bounded submartingale into a positive martingale `Y` and a positive supermartingale
  `Z` (`source_krickeberg_decomposition_reduction`, proved here from the accepted Doob decomposition
  of `X⁺` and the monotone-convergence bound on its compensator, with no convergence
  theorem), then apply the positive-supermartingale statement to `Y` and `Z`.

The remaining sentences of lines 2059–2072 describe how the previous section proved these
theorems and the method of the present section; they are method prose.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Part (i) of Theorem `doobsurmartpos` on the filtered probability space `(Ω, ℱ, μ)`:
every positive supermartingale converges a.s. to an integrable `X_∞ ≥ 0`. -/
def SourceSurmartPosConvergence (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  ∀ X : ℕ → Ω → ℝ, Supermartingale X ℱ μ → (∀ n, 0 ≤ᵐ[μ] X n) →
    ∃ L : Ω → ℝ, 0 ≤ᵐ[μ] L ∧ Integrable L μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))

/-- Part (i) of Theorem `doobsousmartborL1` on `(Ω, ℱ, μ)`: every submartingale bounded in
`L¹` converges a.s. to some `X_∞ ∈ L¹`. -/
def SourceSousmartBorL1Convergence (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  ∀ X : ℕ → Ω → ℝ, Submartingale X ℱ μ →
    BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ) →
    ∃ L : Ω → ℝ, Integrable L μ ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))

/-- Krickeberg's decomposition (source proof of `doobsousmartborL1`, lines 1858–1905):
an `L¹`-bounded submartingale is `X = Y - Z` with `Y` a positive martingale and `Z` a
positive supermartingale.  No convergence theorem is used. -/
theorem source_krickeberg_decomposition_reduction {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hBound : BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) :
    ∃ Y Z : ℕ → Ω → ℝ, Martingale Y ℱ μ ∧ (∀ n, 0 ≤ᵐ[μ] Y n) ∧
      Supermartingale Z ℱ μ ∧ (∀ n, 0 ≤ᵐ[μ] Z n) ∧ X = Y - Z := by
  classical
  let P : ℕ → Ω → ℝ := fun n ω => max (X n ω) 0
  have hPint (n : ℕ) : Integrable (P n) μ := (hX.integrable n).pos_part
  have hPsub : Submartingale P ℱ μ :=
    positivePart_of_submartingale_is_submartingale μ ℱ X hX hPint
  let A := doobExistencePredictablePart ℱ μ P
  let M := doobExistenceMartingalePart ℱ μ P
  obtain ⟨hA0, _, hAint, hAadapt, _, _, _, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ P hPint hPsub.stronglyAdapted
  have hAmono : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) := by
    filter_upwards [doobPredictableCandidate_increasing_and_nonneg_ae ℱ P hPsub] with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω.1
  let C := sSup (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)
  have hC : 0 ≤ C := le_trans (integral_nonneg fun ω => abs_nonneg (X 0 ω))
    (le_csSup hBound (Set.mem_range_self 0))
  obtain ⟨_, hAlim, hAinfInt, _⟩ := doobCompensator_mct_integrable_limit A C hC
    (fun ω => congrFun hA0 ω) (fun n => ((hAadapt n).mono (ℱ.le n)).measurable)
    hAint hAmono (canonical_positivePart_compensator_expectation_bound ℱ X hX hBound)
  let Ainf : Ω → ℝ := fun ω => (doobPositiveAInfinity A ω).toReal
  have hAle (n : ℕ) : A n ≤ᵐ[μ] Ainf := by
    filter_upwards [hAlim, hAmono] with ω hlim hmono
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨n, fun k hk => hmono hk⟩)
  have hAleCE (n : ℕ) : A n ≤ᵐ[μ] μ[Ainf | ℱ n] := by
    have hm := condExp_mono (m := ℱ n) (hAint n) hAinfInt (hAle n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hAadapt n) (hAint n)] at hm
    exact hm
  let Y : ℕ → Ω → ℝ := fun n ω => P 0 ω + M n ω + μ[Ainf | ℱ n] ω
  have hYmart : Martingale Y ℱ μ :=
    ((martingale_const_fun ℱ μ (hPsub.stronglyAdapted 0) (hPint 0)).add hMmart).add
      (martingale_condExp Ainf ℱ μ)
  have hPY (n : ℕ) : P n ≤ᵐ[μ] Y n := by
    filter_upwards [hAleCE n] with ω hω
    have hd := hDecomp n ω
    change P n ω ≤ P 0 ω + M n ω + μ[Ainf | ℱ n] ω
    linarith
  have hYpos (n : ℕ) : 0 ≤ᵐ[μ] Y n := by
    filter_upwards [hPY n] with ω hω
    exact le_trans (le_max_right (X n ω) 0) hω
  have hZsuper : Supermartingale (Y - X) ℱ μ := hYmart.supermartingale.sub_submartingale hX
  have hZpos (n : ℕ) : 0 ≤ᵐ[μ] (Y - X) n := by
    filter_upwards [hPY n] with ω hω
    change 0 ≤ Y n ω - X n ω
    exact sub_nonneg.mpr (le_trans (le_max_left _ _) hω)
  refine ⟨Y, Y - X, hYmart, hYpos, hZsuper, hZpos, ?_⟩
  funext n ω
  simp

/-- `doobsurmartpos ⇒ doobsousmartborL1` on a fixed filtered probability space, through
Krickeberg's decomposition. -/
theorem source_sousmartborL1_of_surmartpos {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (h : SourceSurmartPosConvergence ℱ μ) :
    SourceSousmartBorL1Convergence ℱ μ := by
  intro X hX hBound
  obtain ⟨Y, Z, hY, hYpos, hZ, hZpos, hXYZ⟩ := source_krickeberg_decomposition_reduction ℱ X hX hBound
  obtain ⟨LY, -, hLY, hYconv⟩ := h Y hY.supermartingale hYpos
  obtain ⟨LZ, -, hLZ, hZconv⟩ := h Z hZ hZpos
  refine ⟨LY - LZ, hLY.sub hLZ, ?_⟩
  filter_upwards [hYconv, hZconv] with ω hy hz
  have ht := hy.sub hz
  rw [hXYZ]
  simpa using ht

/-- `doobsousmartborL1 ⇒ doobsurmartpos` on a fixed filtered probability space: a positive
supermartingale `X` gives the `L¹`-bounded submartingale `-X`. -/
theorem source_surmartpos_of_sousmartborL1 {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (h : SourceSousmartBorL1Convergence ℱ μ) :
    SourceSurmartPosConvergence ℱ μ := by
  intro X hX hXpos
  have hsub : Submartingale (-X) ℱ μ := hX.neg
  have hbd : BddAbove (Set.range fun n : ℕ => ∫ ω, |(-X) n ω| ∂μ) := by
    refine ⟨∫ ω, X 0 ω ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    have heq : ∫ ω, |(-X) n ω| ∂μ = ∫ ω, X n ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hXpos n] with ω hω
      simp [abs_of_nonneg hω]
    show ∫ ω, |(-X) n ω| ∂μ ≤ ∫ ω, X 0 ω ∂μ
    rw [heq]
    have h := hX.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    simpa using h
  obtain ⟨L, hL, hconv⟩ := h (-X) hsub hbd
  have hconv' : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (-L ω)) := by
    filter_upwards [hconv] with ω hω
    simpa using hω.neg
  refine ⟨-L, ?_, hL.neg, hconv'⟩
  filter_upwards [hconv', ae_all_iff.mpr hXpos] with ω hω hpos
  exact ge_of_tendsto' hω fun n => hpos n

/-- Lines 2059–2062: on every filtered probability space, the convergence statements of
Theorems `doobsurmartpos` and `doobsousmartborL1` are equivalent, by the two reductions
above (neither convergence theorem is used in the proof). -/
theorem source_surmartpos_iff_sousmartborL1 {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) :
    SourceSurmartPosConvergence ℱ μ ↔ SourceSousmartBorL1Convergence ℱ μ :=
  ⟨source_sousmartborL1_of_surmartpos ℱ, source_surmartpos_of_sousmartborL1 ℱ⟩

/-- Both (equivalent) statements hold (accepted theorems `doobsurmartpos` and
`doobsousmartborL1`), so the equivalence is between true statements, as in the source. -/
theorem source_surmartpos_and_sousmartborL1_hold {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) :
    SourceSurmartPosConvergence ℱ μ ∧ SourceSousmartBorL1Convergence ℱ μ := by
  refine ⟨fun X hX hXpos => ?_, fun X hX hBound => ?_⟩
  · obtain ⟨L, hL0, hL, hconv, -⟩ := positiveSupermartingale_source_convergence ℱ X hX hXpos
    exact ⟨L, hL0, hL, hconv⟩
  · obtain ⟨L, hL, hconv, -⟩ := submartingale_L1_bounded_source_convergence ℱ X hX hBound
    exact ⟨L, hL, hconv⟩

end ProSto.Martingales
