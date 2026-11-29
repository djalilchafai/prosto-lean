import ProSto.Martingales.DoobKrickebergConvergence
import ProSto.Martingales.DoobSubmartingaleNegativePartBoundFromL1
import ProSto.Martingales.SubmartingaleIntegralMonotonicity
import ProSto.Martingales.SourcePositiveSupermartingaleTheorem

/-!
# Submartingales bounded in `L¹` (`doobsousmartborL1`) and Krickeberg's proof

Source: `ch-martingales.tex`, theorem `doobsousmartborL1` (lines 1828–1840),
the summary sentence (lines 1842–1843) and its proof (lines 1845–1897).
The commented lines 1895–1896 are not used.

"Bounded in `L¹`" is the literal `sup_n E|Xₙ| < ∞`, i.e. the range of
`n ↦ ∫ |Xₙ|` is bounded above; `C` is its supremum.
-/

open Filter MeasureTheory
open scoped Topology ProbabilityTheory ENNReal

namespace ProSto.Martingales

/-- `doobsousmartborL1`, items (i), (ii), (iii). -/
theorem source_submartingale_L1_bounded_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) :
    (BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ) →
      ∃ Xinf : Ω → ℝ, Integrable Xinf μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω))) ∧
        (Tendsto (fun n => eLpNorm (X n - Xinf) 1 μ) atTop (𝓝 0) ↔
          UniformIntegrable X 1 μ)) ∧
    (BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ) ↔
      BddAbove (Set.range fun n : ℕ => ∫ ω, max (X n ω) 0 ∂μ)) :=
  ⟨fun h => submartingale_L1_bounded_source_convergence ℱ X hX h,
    submartingale_abs_integrals_bddAbove_iff_positivePart ℱ X hX⟩

/-- Lines 1842–1843: submartingales ("increasing in mean") with bounded
positive parts ("bounded above") converge a.s. to an integrable limit. -/
theorem source_submartingale_increasing_in_mean_bounded_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hPos : BddAbove (Set.range fun n : ℕ => ∫ ω, max (X n ω) 0 ∂μ)) :
    Monotone (fun n => ∫ ω, X n ω ∂μ) ∧
      ∃ Xinf : Ω → ℝ, Integrable Xinf μ ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω)) := by
  refine ⟨fun i j hij => submartingale_integral_mono ℱ X hX hij, ?_⟩
  obtain ⟨L, hL, hconv, _⟩ := submartingale_L1_bounded_source_convergence ℱ X hX
    ((submartingale_abs_integrals_bddAbove_iff_positivePart ℱ X hX).mpr hPos)
  exact ⟨L, hL, hconv⟩

/-- Lines 1846–1848, property (ii) is general: for any sequence of integrable
real variables converging a.s. to an integrable limit, `L¹` convergence is
equivalent to uniform integrability (no martingale hypothesis). -/
theorem source_L1_convergence_iff_UI_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (Xinf : Ω → ℝ)
    (hX : ∀ n, Integrable (X n) μ) (hXinf : Integrable Xinf μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω))) :
    Tendsto (fun n => eLpNorm (X n - Xinf) 1 μ) atTop (𝓝 0) ↔
      UniformIntegrable X 1 μ :=
  tendsto_L1_iff_uniformIntegrable_of_ae_tendsto X Xinf
    (fun n => memLp_one_iff_integrable.mpr (hX n)) (memLp_one_iff_integrable.mpr hXinf) hAE

/-- Lines 1847–1854: Fatou's lemma,
`E|X∞| = E(liminf |Xₙ|) ≤ liminf E|Xₙ| ≤ sup E|Xₙ| < ∞`, so `X∞ ∈ L¹`,
for any measurable sequence with an a.s. limit and bounded `L¹` norms. -/
theorem source_fatou_limit_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (Xinf : Ω → ℝ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω)))
    (hInt : ∀ n, Integrable (X n) μ)
    (hBound : BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) :
    (∫⁻ ω, ENNReal.ofReal |Xinf ω| ∂μ) =
        ∫⁻ ω, liminf (fun n => ENNReal.ofReal |X n ω|) atTop ∂μ ∧
      (∫⁻ ω, liminf (fun n => ENNReal.ofReal |X n ω|) atTop ∂μ) ≤
        liminf (fun n => ∫⁻ ω, ENNReal.ofReal |X n ω| ∂μ) atTop ∧
      liminf (fun n => ∫⁻ ω, ENNReal.ofReal |X n ω| ∂μ) atTop ≤
        ENNReal.ofReal (sSup (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) ∧
      ENNReal.ofReal (sSup (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) < ∞ ∧
      Integrable Xinf μ := by
  have hEq : (fun ω => ENNReal.ofReal |Xinf ω|) =ᵐ[μ]
      fun ω => liminf (fun n => ENNReal.ofReal |X n ω|) atTop := by
    filter_upwards [hAE] with ω hω
    exact (((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp hω).liminf_eq.symm
  have h1 := lintegral_congr_ae hEq
  have hgMeas (n : ℕ) : Measurable fun ω => ENNReal.ofReal |X n ω| :=
    ENNReal.measurable_ofReal.comp (hMeas n).abs
  have h2 := lintegral_liminf_le (μ := μ) (u := atTop) hgMeas
  have hEach (n : ℕ) : ∫⁻ ω, ENNReal.ofReal |X n ω| ∂μ ≤
      ENNReal.ofReal (sSup (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n).abs
      (Eventually.of_forall fun ω => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hBound ⟨n, rfl⟩)
  have h3 : liminf (fun n => ∫⁻ ω, ENNReal.ofReal |X n ω| ∂μ) atTop ≤
      ENNReal.ofReal (sSup (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hEach)
  have hfin : (∫⁻ ω, ENNReal.ofReal |Xinf ω| ∂μ) < ∞ :=
    lt_of_le_of_lt (h1.trans_le (h2.trans h3)) ENNReal.ofReal_lt_top
  have hLmeas : AEStronglyMeasurable Xinf μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hMeas n).aestronglyMeasurable) hAE
  refine ⟨h1, h2, h3, ENNReal.ofReal_lt_top, ⟨hLmeas, ?_⟩⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa [Real.norm_eq_abs] using hfin

/-- Lines 1855–1860: `E(Xₙ⁺) - E(Xₙ⁻) = E(Xₙ) ≥ E(X₀)`, hence
`E(Xₙ⁻) ≤ sup E(X⁺) - E(X₀)` (when `sup E(X⁺) < ∞`). -/
theorem source_submartingale_negative_part_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (n : ℕ) :
    (∫ ω, max (X n ω) 0 ∂μ) - (∫ ω, max (-X n ω) 0 ∂μ) = ∫ ω, X n ω ∂μ ∧
      (∫ ω, X 0 ω ∂μ) ≤ ∫ ω, X n ω ∂μ ∧
      (BddAbove (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ) →
        ∫ ω, max (-X n ω) 0 ∂μ ≤
          sSup (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ) - ∫ ω, X 0 ω ∂μ) := by
  refine ⟨?_, submartingale_integral_mono ℱ X hX (Nat.zero_le n),
    fun h => submartingale_negativePart_integral_le_sSup ℱ X hX h n⟩
  have hI := hX.integrable n
  rw [← integral_sub hI.pos_part hI.neg_part]
  congr 1
  funext ω
  rcases le_total (X n ω) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

/-- Krickeberg's decomposition, lines 1860–1894.  With `P = X⁺`, its Doob
decomposition `P = P₀ + M + A`, `A∞ = sup A`, `Y = P₀ + M + E(A∞ | ℱ)` and
`Z = Y - X`:
`X⁺` is a submartingale; `0 ≤ Aₙ ↗ A∞` a.s. in `[0,∞]`;
`E(Aₙ) = E(Xₙ⁺) - E(X₀⁺) ≤ C`; `E(A∞) ≤ C` (monotone convergence);
`Y` is a martingale, hence a supermartingale, with `Y ≥ X⁺ ≥ 0`;
`Z` is a supermartingale with `Z ≥ X⁻ ≥ 0`; and `X = Y - Z`. -/
theorem source_krickeberg_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hBound : BddAbove (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)) :
    let C := sSup (Set.range fun n : ℕ => ∫ ω, |X n ω| ∂μ)
    let P : ℕ → Ω → ℝ := fun n ω => max (X n ω) 0
    let A := doobExistencePredictablePart ℱ μ P
    let M := doobExistenceMartingalePart ℱ μ P
    let Ainf : Ω → ℝ≥0∞ := doobPositiveAInfinity A
    let Y : ℕ → Ω → ℝ := fun n ω => P 0 ω + M n ω + μ[fun ω => (Ainf ω).toReal | ℱ n] ω
    let Z : ℕ → Ω → ℝ := fun n ω => Y n ω - X n ω
    Submartingale P ℱ μ ∧
    (Martingale M ℱ μ ∧ M 0 = 0 ∧ A 0 = 0 ∧
      (∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) ∧
      ∀ n ω, P n ω = P 0 ω + M n ω + A n ω) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => A n ω) ∧ (∀ n, 0 ≤ A n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (A n ω)) atTop (𝓝 (Ainf ω))) ∧
    (∀ n, ∫ ω, A n ω ∂μ = (∫ ω, P n ω ∂μ) - ∫ ω, P 0 ω ∂μ ∧ ∫ ω, A n ω ∂μ ≤ C) ∧
    ((∫⁻ ω, Ainf ω ∂μ) ≤ ENNReal.ofReal C ∧ (∀ᵐ ω ∂μ, Ainf ω < ∞) ∧
      Integrable (fun ω => (Ainf ω).toReal) μ) ∧
    (Martingale Y ℱ μ ∧ Supermartingale Y ℱ μ ∧
      (∀ n, P n ≤ᵐ[μ] Y n) ∧ (∀ n, 0 ≤ᵐ[μ] Y n)) ∧
    (Supermartingale Z ℱ μ ∧
      (∀ n, (fun ω => max (-X n ω) 0) ≤ᵐ[μ] Z n) ∧ (∀ n, 0 ≤ᵐ[μ] Z n)) ∧
    (∀ n ω, X n ω = Y n ω - Z n ω) := by
  classical
  intro C P A M Ainf Y Z
  have hPint (n : ℕ) : Integrable (P n) μ := (hX.integrable n).pos_part
  have hPsub : Submartingale P ℱ μ :=
    positivePart_of_submartingale_is_submartingale μ ℱ X hX hPint
  obtain ⟨hA0, hM0, hAint, hAadapt, hMint, _, hApred, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ P hPint hPsub.stronglyAdapted
  have hAmono : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) ∧ ∀ n, 0 ≤ A n ω := by
    filter_upwards [doobPredictableCandidate_increasing_and_nonneg_ae ℱ P hPsub] with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω
  have hC : 0 ≤ C := le_trans (integral_nonneg fun ω => abs_nonneg (X 0 ω))
    (le_csSup hBound (Set.mem_range_self 0))
  have hAbound := canonical_positivePart_compensator_expectation_bound ℱ X hX hBound
  obtain ⟨hAfin, hAlim, hAinfInt, hAinfLe⟩ := doobCompensator_mct_integrable_limit A C hC
    (fun ω => congrFun hA0 ω) (fun n => ((hAadapt n).mono (ℱ.le n)).measurable)
    hAint (hAmono.mono fun _ h => h.1) hAbound
  -- expectation identity
  have hMexp (n : ℕ) : ∫ ω, M n ω ∂μ = 0 := by
    calc ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae (hMmart.condExp_ae_eq (Nat.zero_le n))
      _ = 0 := by simp [show M 0 = 0 from hM0]
  have hAid (n : ℕ) : ∫ ω, A n ω ∂μ = (∫ ω, P n ω ∂μ) - ∫ ω, P 0 ω ∂μ := by
    have hpt : A n = fun ω => P n ω - P 0 ω - M n ω := by
      funext ω; have := hDecomp n ω; linarith
    rw [hpt]
    change ∫ ω, (P n ω - P 0 ω) - M n ω ∂μ = _
    have h1 : Integrable (fun ω => P n ω - P 0 ω) μ := (hPint n).sub (hPint 0)
    have h2 : Integrable (fun ω => M n ω) μ := hMint n
    rw [integral_sub h1 h2, integral_sub (hPint n) (hPint 0), hMexp n, sub_zero]
  -- A∞ lower integral
  have hAinfLint : (∫⁻ ω, Ainf ω ∂μ) ≤ ENNReal.ofReal C := by
    have hE : (fun ω => ENNReal.ofReal (Ainf ω).toReal) =ᵐ[μ] Ainf := by
      filter_upwards [hAfin] with ω hω
      exact ENNReal.ofReal_toReal hω.ne
    rw [← lintegral_congr_ae hE, ← ofReal_integral_eq_lintegral_ofReal hAinfInt
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal hAinfLe
  -- Y and Z
  let Ainfr : Ω → ℝ := fun ω => (Ainf ω).toReal
  have hAle (n : ℕ) : A n ≤ᵐ[μ] Ainfr := by
    filter_upwards [hAlim, hAmono] with ω hlim hmono
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨n, fun k hk => hmono.1 hk⟩)
  have hAleCE (n : ℕ) : A n ≤ᵐ[μ] μ[Ainfr | ℱ n] := by
    have hm := condExp_mono (m := ℱ n) (hAint n) hAinfInt (hAle n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hAadapt n) (hAint n)] at hm
    exact hm
  have hYmart : Martingale Y ℱ μ :=
    ((martingale_const_fun ℱ μ (hPsub.stronglyAdapted 0) (hPint 0)).add hMmart).add
      (martingale_condExp Ainfr ℱ μ)
  have hPY (n : ℕ) : P n ≤ᵐ[μ] Y n := by
    filter_upwards [hAleCE n] with ω hω
    have hd := hDecomp n ω
    change P n ω ≤ P 0 ω + M n ω + μ[Ainfr | ℱ n] ω
    linarith
  have hYpos (n : ℕ) : 0 ≤ᵐ[μ] Y n := by
    filter_upwards [hPY n] with ω hω
    exact le_trans (le_max_right (X n ω) 0) hω
  have hZsuper : Supermartingale Z ℱ μ := hYmart.supermartingale.sub_submartingale hX
  have hZneg (n : ℕ) : (fun ω => max (-X n ω) 0) ≤ᵐ[μ] Z n := by
    filter_upwards [hPY n] with ω hω
    change max (-X n ω) 0 ≤ Y n ω - X n ω
    have : max (X n ω) 0 - X n ω = max (-X n ω) 0 := by
      rcases le_total (X n ω) 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    change max (X n ω) 0 ≤ Y n ω at hω
    linarith
  have hZpos (n : ℕ) : 0 ≤ᵐ[μ] Z n := by
    filter_upwards [hZneg n] with ω hω
    exact le_trans (le_max_right _ _) hω
  refine ⟨hPsub, ⟨hMmart, hM0, hA0, hApred, hDecomp⟩, ?_, fun n => ⟨hAid n, hAbound n⟩,
    ⟨hAinfLint, hAfin, hAinfInt⟩, ⟨hYmart, hYmart.supermartingale, hPY, hYpos⟩,
    ⟨hZsuper, hZneg, hZpos⟩, fun n ω => by simp [Z]⟩
  filter_upwards [hAmono] with ω hω
  refine ⟨hω.1, hω.2, ?_⟩
  have hm : Monotone fun n => ENNReal.ofReal (A n ω) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (hω.1 hij)
  simpa [Ainf, doobPositiveAInfinity] using tendsto_atTop_iSup hm

/-- Lines 1861–1871 with the footnote: it suffices to write `X = Y - Z` with
`Y, Z` positive supermartingales and apply `doobsurmartpos`: `Y∞, Z∞ ∈ L¹`
are finite a.s., `X∞ = Y∞ - Z∞` makes sense, is in `L¹`, and `Xₙ → X∞` a.s. -/
theorem source_krickeberg_reduction
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X Y Z : ℕ → Ω → ℝ)
    (hY : Supermartingale Y ℱ μ) (hYpos : ∀ n, 0 ≤ᵐ[μ] Y n)
    (hZ : Supermartingale Z ℱ μ) (hZpos : ∀ n, 0 ≤ᵐ[μ] Z n)
    (hXYZ : ∀ n ω, X n ω = Y n ω - Z n ω) :
    ∃ Yinf Zinf : Ω → ℝ, Integrable Yinf μ ∧ Integrable Zinf μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Yinf ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Zinf ω))) ∧
      Integrable (fun ω => Yinf ω - Zinf ω) μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Yinf ω - Zinf ω)) := by
  obtain ⟨Yl, _, hYl, hYc, _⟩ := source_positive_supermartingale_theorem ℱ Y hY hYpos
  obtain ⟨Zl, _, hZl, hZc, _⟩ := source_positive_supermartingale_theorem ℱ Z hZ hZpos
  have hYi := memLp_one_iff_integrable.mp hYl
  have hZi := memLp_one_iff_integrable.mp hZl
  refine ⟨Yl, Zl, hYi, hZi, hYc, hZc, hYi.sub hZi, ?_⟩
  filter_upwards [hYc, hZc] with ω hy hz
  simpa [hXYZ] using hy.sub hz

end ProSto.Martingales
