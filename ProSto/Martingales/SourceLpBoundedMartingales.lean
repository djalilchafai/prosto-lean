import ProSto.Martingales.LpBoundedSourceTheoremWithSubcritical
import ProSto.Martingales.DoobKrickebergConvergence
import ProSto.Martingales.ConvexTransformSubmartingale

/-!
# Martingales bounded in `L^p`, `p > 1` (`martborLp`)

Source: `ch-martingales.tex`, lines 1937–1997 (sentence before the theorem,
theorem `martborLp`, the sentence after it, and its proof).  The commented
lines 1954–1955 and the commented fragment `%$M_\infty\in L^p$,` of line 1975
are not used.

Thin endpoints over the accepted assembly
`martingale_or_positive_submartingale_Lp_bounded_source_with_subcritical`
and the accepted `doobsousmartborL1` theorem, plus short source-step proofs.
Boundedness in `L^p` is the literal `sup_n E(|M_n|^p) < ∞`, written as a
finite supremum of lower integrals.
-/

open Filter MeasureTheory
open scoped Topology ProbabilityTheory ENNReal NNReal

namespace ProSto.Martingales

/-- `martborLp`, items (i) and (ii), for a martingale or an a.s. nonnegative
submartingale bounded in `L^p`, for a real `p > 1`. -/
theorem source_lp_bounded_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    ∃ Minf : Ω → ℝ, MemLp Minf (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω))) ∧
      Tendsto (fun n => eLpNorm (M n - Minf) (ENNReal.ofReal p) μ) atTop (𝓝 0) ∧
      MemLp (fun ω => ⨆ n, |M n ω|) (ENNReal.ofReal p) μ ∧
      (∫ ω, (⨆ n, |M n ω|) ^ p ∂μ) ≤
        (p / (p - 1)) ^ p * ∫ ω, |Minf ω| ^ p ∂μ ∧
      Tendsto (fun n => ∫ ω, |M n ω| ^ p ∂μ) atTop (𝓝 (∫ ω, |Minf ω| ^ p ∂μ)) ∧
      (∫ ω, |Minf ω| ^ p ∂μ) = ⨆ n, ∫ ω, |M n ω| ^ p ∂μ := by
  obtain ⟨L, hL, hAE, hLp, hS, hSharp, hMoment, _, hSup⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_theorem ℱ M hCase p hp hBound
  exact ⟨L, hL, hAE, hLp, hS, hSharp, hMoment, hSup⟩

/-- Moment bound in `L^p` gives integrability of `|M_n|^p` and an `L¹` bound. -/
theorem source_lp_bounded_moment_facts
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hMeas : ∀ n, AEStronglyMeasurable (M n) μ)
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    (∀ n, MemLp (M n) (ENNReal.ofReal p) μ) ∧
      (∀ n, Integrable (fun ω => |M n ω| ^ p) μ) ∧
      BddAbove (Set.range fun n : ℕ => ∫ ω, |M n ω| ∂μ) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := lpBounded_norm_bound_of_moment_bound M hMeas p hp0 hBound
  have hMem (n : ℕ) : MemLp (M n) (ENNReal.ofReal p) μ := by
    exact lt_of_le_of_lt (hC n) ENNReal.coe_lt_top
  have hInt (n : ℕ) : Integrable (fun ω => |M n ω| ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      (hMem n).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  refine ⟨hMem, hInt, ⟨(C : ℝ), ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  show ∫ ω, |M n ω| ∂μ ≤ C
  have h1 : eLpNorm (M n) 1 μ ≤ C := by
    refine le_trans (eLpNorm_le_eLpNorm_of_exponent_le ?_) (hC n)
    simpa using (ENNReal.one_le_ofReal.mpr hp.le)
  have hE : ∫ ω, |M n ω| ∂μ = (eLpNorm (M n) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (hMeas n)]
    simp [Real.norm_eq_abs]
    all_goals exact hMeas n
  rw [hE]
  exact ENNReal.toReal_le_of_le_ofReal C.2 (by simpa using h1)

/-- Line 1958: such a *martingale* is closed: `Mₙ = E(M∞ | ℱₙ)` a.s. -/
theorem source_lp_bounded_martingale_closed
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    ∃ Minf : Ω → ℝ, MemLp Minf (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω))) ∧
      ∀ n, M n =ᵐ[μ] μ[Minf | ℱ n] := by
  obtain ⟨L, hSub, hL, hAE, _⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_with_subcritical ℱ M
      (Or.inl hM) p hp hBound
  obtain ⟨_, _, hL1, hT1⟩ := hSub 1 le_rfl hp
  simp only [ENNReal.ofReal_one] at hL1 hT1
  exact ⟨L, hL, hAE, fun n =>
    hM.eq_condExp_of_tendsto_eLpNorm (memLp_one_iff_integrable.mp hL1) hT1 n⟩

/-- Lines 1937–1938: the theorem generalizes `martborL2`: a martingale bounded
in `L²` converges a.s. and in `L²` to some `M∞ ∈ L²`. -/
theorem source_lp_bounded_generalizes_L2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ (2 : ℝ)) ∂μ) < ∞) :
    ∃ Minf : Ω → ℝ, MemLp Minf 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω))) ∧
      Tendsto (fun n => eLpNorm (M n - Minf) 2 μ) atTop (𝓝 0) := by
  obtain ⟨L, hL, hAE, hLp, _⟩ :=
    source_lp_bounded_theorem ℱ M (Or.inl hM) 2 one_lt_two hBound
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by simp
  rw [h2] at hL hLp
  exact ⟨L, hL, hAE, hLp⟩

/-- Proof, lines 1962–1966: `(Mₙ)` is a submartingale bounded in `L¹`, so by
`doobsousmartborL1` it converges a.s. to `M∞ ∈ L¹`; Fatou gives
`E|M∞|^p ≤ liminf E|Mₙ|^p ≤ sup E|Mₙ|^p < ∞`, hence `M∞ ∈ L^p`. -/
theorem source_lp_bounded_proof_ae_limit_fatou
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    Submartingale M ℱ μ ∧
      BddAbove (Set.range fun n : ℕ => ∫ ω, |M n ω| ∂μ) ∧
      ∃ Minf : Ω → ℝ, Integrable Minf μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω))) ∧
        (∫⁻ ω, ENNReal.ofReal (|Minf ω| ^ p) ∂μ) ≤
          liminf (fun n => ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) atTop ∧
        liminf (fun n => ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) atTop ≤
          ⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ ∧
        MemLp Minf (ENNReal.ofReal p) μ := by
  obtain ⟨hSub, _⟩ := lpSource_submartingale_and_abs ℱ M hCase
  have hMeasAE (n : ℕ) : AEStronglyMeasurable (M n) μ :=
    (hSub.integrable n).aestronglyMeasurable
  obtain ⟨_, _, hL1⟩ := source_lp_bounded_moment_facts M hMeasAE p hp hBound
  obtain ⟨L, hLint, hAE, _⟩ := submartingale_L1_bounded_source_convergence ℱ M hSub hL1
  have hMeas (n : ℕ) : Measurable (M n) :=
    ((hSub.stronglyAdapted n).mono (ℱ.le n)).measurable
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (|M n ω| ^ p)
  have hgMeas (n : ℕ) : Measurable (g n) :=
    ENNReal.measurable_ofReal.comp ((hMeas n).abs.pow_const p)
  have hcont : Continuous fun x : ℝ => ENNReal.ofReal (|x| ^ p) :=
    ENNReal.continuous_ofReal.comp
      (continuous_abs.rpow_const fun _ => Or.inr (by linarith))
  have hEq : (fun ω => ENNReal.ofReal (|L ω| ^ p)) =ᵐ[μ]
      fun ω => liminf (fun n => g n ω) atTop := by
    filter_upwards [hAE] with ω hω
    exact ((hcont.tendsto _).comp hω).liminf_eq.symm
  have hFatou : (∫⁻ ω, ENNReal.ofReal (|L ω| ^ p) ∂μ) ≤
      liminf (fun n => ∫⁻ ω, g n ω ∂μ) atTop := by
    rw [lintegral_congr_ae hEq]
    exact lintegral_liminf_le hgMeas
  have hLiminfLe : liminf (fun n => ∫⁻ ω, g n ω ∂μ) atTop ≤
      ⨆ n, ∫⁻ ω, g n ω ∂μ :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun n => le_iSup
      (fun n => ∫⁻ ω, g n ω ∂μ) n)
  obtain ⟨L', hL', hAE', _⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_theorem ℱ M hCase p hp hBound
  have hLL' : L =ᵐ[μ] L' := by
    filter_upwards [hAE, hAE'] with ω h h'
    exact tendsto_nhds_unique h h'
  exact ⟨hSub, hL1, L, hLint, hAE, hFatou, hLiminfLe, hL'.ae_eq hLL'.symm⟩

/-- Proof, lines 1968–1973: for every `1 ≤ r < p`, `(|Mₙ|^r)` is bounded in
`L^{p/r}`, hence uniformly integrable (de la Vallée Poussin), and the
`L^r` u.i. dominated convergence gives `M∞ ∈ L^r` and `Mₙ → M∞` in `L^r`.
No martingale property is used: only measurability, the a.s. limit and the
`L^p` bound. -/
theorem source_lp_bounded_proof_subcritical
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (M n))
    (Minf : Ω → ℝ) (hLMeas : AEStronglyMeasurable Minf μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω)))
    (p : ℝ) (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞)
    (r : ℝ) (hr : 1 ≤ r) (hrp : r < p) :
    1 < p / r ∧
    (∃ C : ℝ≥0, ∀ n,
      eLpNorm (fun ω => |M n ω| ^ r) (ENNReal.ofReal (p / r)) μ ≤ C) ∧
    ProSto.Basics.IsUniformlyIntegrable μ (fun n ω => ‖M n ω‖₊ ^ r) ∧
    MemLp Minf (ENNReal.ofReal r) μ ∧
    Tendsto (fun n => eLpNorm (M n - Minf) (ENNReal.ofReal r) μ) atTop (𝓝 0) :=
  ⟨(one_lt_div (by linarith)).mpr hrp,
    lpSource_subcritical_convergence_of_ae_limit M hMeas Minf hLMeas hAE p r hr hrp hBound⟩

/-- Proof, lines 1975–1981: `(|Mₙ|)` is a nonnegative submartingale; Doob's
maximal inequality and monotone convergence give
`E(sup |Mₙ|^p) ≤ (p/(p-1))^p sup E(|Mₙ|^p) < ∞`, so `sup |Mₙ| ∈ L^p`, i.e.
`sup |Mₙ|^p ∈ L¹`. -/
theorem source_lp_bounded_proof_maximal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    Submartingale (fun n ω => |M n ω|) ℱ μ ∧
      BddAbove (Set.range fun n => ∫ ω, |M n ω| ^ p ∂μ) ∧
      (∫ ω, (⨆ n, |M n ω|) ^ p ∂μ) ≤
        (p / (p - 1)) ^ p * ⨆ n, ∫ ω, |M n ω| ^ p ∂μ ∧
      MemLp (fun ω => ⨆ n, |M n ω|) (ENNReal.ofReal p) μ ∧
      Integrable (fun ω => (⨆ n, |M n ω|) ^ p) μ := by
  obtain ⟨_, hAbs⟩ := lpSource_submartingale_and_abs ℱ M hCase
  obtain ⟨L, _, _, _, hS, hSharp, hMoment, hMono, hSup⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_theorem ℱ M hCase p hp hBound
  have hp0 : 0 < p := by linarith
  have hInt : Integrable (fun ω => (⨆ n, |M n ω|) ^ p) μ := by
    have h := hS.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    refine h.congr (Eventually.of_forall fun ω => ?_)
    have hn : 0 ≤ ⨆ n, |M n ω| := Real.iSup_nonneg fun n => abs_nonneg _
    simp [Real.norm_eq_abs, abs_of_nonneg hn]
  refine ⟨hAbs, ⟨∫ ω, |L ω| ^ p ∂μ, ?_⟩, ?_, hS, hInt⟩
  · rintro _ ⟨n, rfl⟩
    exact hMono.ge_of_tendsto hMoment n
  · rw [← hSup]; exact hSharp

/-- Proof, lines 1982–1994: `E|M∞|^p = lim E|Mₙ|^p = sup E|Mₙ|^p < ∞`, the last
equality coming from monotonicity of `n ↦ E|Mₙ|^p`, because `(|Mₙ|^p)` is
itself a submartingale (`x ≥ 0 ↦ x^p` convex nondecreasing). -/
theorem source_lp_bounded_proof_moment_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    Submartingale (fun n ω => |M n ω| ^ p) ℱ μ ∧
      Monotone (fun n => ∫ ω, |M n ω| ^ p ∂μ) ∧
      ∃ Minf : Ω → ℝ, MemLp Minf (ENNReal.ofReal p) μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω))) ∧
        Tendsto (fun n => ∫ ω, |M n ω| ^ p ∂μ) atTop (𝓝 (∫ ω, |Minf ω| ^ p ∂μ)) ∧
        (∫ ω, |Minf ω| ^ p ∂μ) = ⨆ n, ∫ ω, |M n ω| ^ p ∂μ ∧
        (∫⁻ ω, ENNReal.ofReal (|Minf ω| ^ p) ∂μ) < ∞ := by
  obtain ⟨hSub, hAbs⟩ := lpSource_submartingale_and_abs ℱ M hCase
  obtain ⟨_, hInt, _⟩ := source_lp_bounded_moment_facts M
    (fun n => (hSub.integrable n).aestronglyMeasurable) p hp hBound
  obtain ⟨L, hL, hAE, _, _, _, hMoment, hMono, hSup⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_theorem ℱ M hCase p hp hBound
  have hp0 : 0 < p := by linarith
  -- φ x = (max x 0)^p is convex and nondecreasing on ℝ.
  let φ : ℝ → ℝ := fun x => (max x 0) ^ p
  have hφmono : Monotone φ := fun x y hxy =>
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max hxy le_rfl) hp0.le
  have hφconv : ConvexOn ℝ Set.univ φ := by
    have hmax : ConvexOn ℝ Set.univ (fun x : ℝ => max x 0) := by
      have h1 : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x) := convexOn_id convex_univ
      have h2 : ConvexOn ℝ (Set.univ : Set ℝ) (fun _ : ℝ => (0 : ℝ)) :=
        convexOn_const _ convex_univ
      exact h1.sup h2
    have himg : (fun x : ℝ => max x 0) '' Set.univ ⊆ Set.Ici (0 : ℝ) := by
      rintro _ ⟨x, _, rfl⟩; exact Set.mem_Ici.mpr (le_max_right x 0)
    have hpow : ConvexOn ℝ ((fun x : ℝ => max x 0) '' Set.univ) (fun x : ℝ => x ^ p) := by
      refine (convexOn_rpow hp.le).subset himg ?_
      have : (fun x : ℝ => max x 0) '' Set.univ = Set.Ici (0 : ℝ) := by
        apply le_antisymm himg
        intro y hy; exact ⟨y, trivial, max_eq_left hy⟩
      rw [this]; exact convex_Ici 0
    exact hpow.comp hmax (fun x hx y hy hxy =>
      Real.rpow_le_rpow (by obtain ⟨z, _, rfl⟩ := hx; exact le_max_right z 0) hxy hp0.le)
  have hφabs (x : ℝ) : φ |x| = |x| ^ p := by simp [φ, abs_nonneg]
  have hSubP : Submartingale (fun n ω => φ (|M n ω|)) ℱ μ :=
    convex_increasing_transform_of_submartingale μ ℱ _ φ hAbs hφconv hφmono
      (fun n => (hInt n).congr (Eventually.of_forall fun ω => (hφabs _).symm))
  have hEqF : (fun n ω => φ (|M n ω|)) = fun n ω => |M n ω| ^ p := by
    funext n ω; exact hφabs _
  rw [hEqF] at hSubP
  refine ⟨hSubP, hMono, L, hL, hAE, hMoment, hSup, ?_⟩
  have hLint := hL.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hLint
  have h := hLint.lintegral_lt_top
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) h
  simp [Real.norm_eq_abs]

/-- Proof, lines 1995–1997: domination
`|Mₙ - M∞|^p ≤ 2^{p-1}(sup_k |M_k|^p + |M∞|^p) ∈ L¹` almost surely for all `n`. -/
theorem source_lp_bounded_proof_domination
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    ∃ Minf : Ω → ℝ, MemLp Minf (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω))) ∧
      (∀ᵐ ω ∂μ, ∀ n, |M n ω - Minf ω| ^ p ≤
        2 ^ (p - 1) * ((⨆ k, |M k ω|) ^ p + |Minf ω| ^ p)) ∧
      Integrable (fun ω => 2 ^ (p - 1) * ((⨆ k, |M k ω|) ^ p + |Minf ω| ^ p)) μ := by
  obtain ⟨L, hL, hAE, _, hS, _⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_theorem ℱ M hCase p hp hBound
  obtain ⟨_, _, _, _, hSInt⟩ := source_lp_bounded_proof_maximal ℱ M hCase p hp hBound
  have hp0 : 0 < p := by linarith
  have hLint := hL.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hLint
  refine ⟨L, hL, hAE, ?_, ((hSInt.add (hLint.congr (Eventually.of_forall fun ω => by
    simp [Real.norm_eq_abs]))).const_mul _)⟩
  filter_upwards [hAE] with ω hω n
  have hBdd : BddAbove (Set.range fun k => |M k ω|) := by
    exact (hω.abs).bddAbove_range
  have hle : |M n ω| ≤ ⨆ k, |M k ω| := le_ciSup hBdd n
  calc |M n ω - L ω| ^ p ≤ (|M n ω| + |L ω|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hp0.le
    _ ≤ ((⨆ k, |M k ω|) + |L ω|) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
    _ ≤ 2 ^ (p - 1) * ((⨆ k, |M k ω|) ^ p + |L ω| ^ p) :=
        lpSource_add_rpow_le _ _ p (le_trans (abs_nonneg _) hle) (abs_nonneg _) hp.le

end ProSto.Martingales
