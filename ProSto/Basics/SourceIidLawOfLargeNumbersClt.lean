import ProSto.Basics.SourceConvergenceConverses
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.CentralLimitTheorem

/-! Strong law, central limit theorem and the weak law obtained by Slutsky,
ch-rappels.tex lines 522–545. The variable `X` lives on its own probability
space `(Ω', P')`; the copies `X₁, X₂, …` live on `(Ω, P)` and are written
`Xs 0, Xs 1, …` (so `X₁ + ⋯ + Xₙ = ∑ k ∈ range n, Xs k`). -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Basics

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Lines 522–532, almost sure part of the strong law. -/
theorem source_iid_strong_law_ae (P : Measure Ω) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (X : Ω' → ℝ) (Xs : ℕ → Ω → ℝ)
    (hX : Integrable X P') (hi : iIndepFun Xs P) (hl : ∀ k, IdentDistrib (Xs k) X P P') :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ k ∈ range n, Xs k ω) / n) atTop
      (𝓝 (∫ z, X z ∂P')) := by
  have hid : ∀ k, IdentDistrib (Xs k) (Xs 0) P P := fun k => (hl k).trans (hl 0).symm
  have h := strong_law_ae_real Xs ((hl 0).integrable_iff.mpr hX)
    (fun i j hij => hi.indepFun hij) hid
  rwa [(hl 0).integral_eq] at h

/-- Lines 522–532, `L¹` part of the strong law, both as the `L¹` seminorm and as
the real expectation `E|(X₁+⋯+Xₙ)/n - m| → 0` (the averages are integrable). -/
theorem source_iid_strong_law_L1 (P : Measure Ω) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (X : Ω' → ℝ) (Xs : ℕ → Ω → ℝ)
    (hX : Integrable X P') (hi : iIndepFun Xs P) (hl : ∀ k, IdentDistrib (Xs k) X P P') :
    let A := fun (n : ℕ) ω => (∑ k ∈ range n, Xs k ω) / n
    (∀ n, Integrable (A n) P) ∧
    Tendsto (fun n => eLpNorm (fun ω => A n ω - ∫ z, X z ∂P') 1 P) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, |A n ω - ∫ z, X z ∂P'| ∂P) atTop (𝓝 0) := by
  intro A
  have hid : ∀ k, IdentDistrib (Xs k) (Xs 0) P P := fun k => (hl k).trans (hl 0).symm
  have hint : ∀ k, Integrable (Xs k) P := fun k => (hl k).integrable_iff.mpr hX
  have hAi : ∀ n, Integrable (A n) P := fun n =>
    (integrable_finsetSum _ fun k _ => hint k).div_const _
  have h := strong_law_Lp (p := 1) le_rfl ENNReal.one_ne_top Xs
    (memLp_one_iff_integrable.mpr (hint 0)) (fun i j hij => hi.indepFun hij) hid
  rw [(hl 0).integral_eq] at h
  have hE : Tendsto (fun n => eLpNorm (fun ω => A n ω - ∫ z, X z ∂P') 1 P) atTop (𝓝 0) := by
    refine h.congr fun n => ?_
    congr 1; ext ω; simp only [A, smul_eq_mul, div_eq_inv_mul]
  refine ⟨hAi, hE, ?_⟩
  have key (n : ℕ) : ∫ ω, |A n ω - ∫ z, X z ∂P'| ∂P
      = (eLpNorm (fun ω => A n ω - ∫ z, X z ∂P') 1 P).toReal := by
    have hasm : AEStronglyMeasurable (fun ω => A n ω - ∫ z, X z ∂P') P :=
      (hAi n).aestronglyMeasurable.sub aestronglyMeasurable_const
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hasm]
    · rfl
    · exact hasm
  simp_rw [key]
  rw [← ENNReal.toReal_zero]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE

/-- Lines 534–541: central limit theorem. With `m = E X` and
`σ² = Var X = E((X-m)²) = E(X²) - m² > 0`, the two displayed normalized
expressions coincide and converge in law to `N(0,1)` (any variable `Z` with
that law, on any probability space). -/
theorem source_iid_central_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (X : Ω' → ℝ) (Xs : ℕ → Ω → ℝ)
    (hX : MemLp X 2 P') (hi : iIndepFun Xs P) (hl : ∀ k, IdentDistrib (Xs k) X P P')
    (hv : 0 < Var[X; P'])
    {Ω'' : Type*} [MeasurableSpace Ω''] (P'' : Measure Ω'') [IsProbabilityMeasure P'']
    (Z : Ω'' → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) P'') :
    let m := ∫ z, X z ∂P'
    let σ := Real.sqrt (Var[X; P'])
    (Var[X; P'] = ∫ z, (X z - m)^2 ∂P' ∧ Var[X; P'] = (∫ z, X z^2 ∂P') - m^2) ∧
    (∀ n : ℕ, ∀ ω, Real.sqrt n / σ * ((∑ k ∈ range n, Xs k ω) / n - m)
        = (∑ k ∈ range n, (Xs k ω - m)) / (Real.sqrt n * σ)) ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n / σ * ((∑ k ∈ range n, Xs k ω) / n - m))
      atTop Z (fun _ => P) P'' := by
  intro m σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ2 : σ^2 = Var[X; P'] := Real.sq_sqrt hv.le
  have hXm : AEMeasurable X P' := hX.aestronglyMeasurable.aemeasurable
  refine ⟨⟨variance_eq_integral hXm, variance_eq_sub hX⟩, ?_, ?_⟩
  · intro n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hn'.le]
  · let f : ℝ → ℝ := fun x => (x - m) / σ
    have hf : Measurable f := by fun_prop
    let Y : ℕ → Ω → ℝ := fun k => f ∘ Xs k
    have hYi : iIndepFun Y P := hi.comp (fun _ => f) (fun _ => hf)
    have hYl : ∀ k, IdentDistrib (Y k) (f ∘ X) P P' := fun k => (hl k).comp hf
    have hYid : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k => (hYl k).trans (hYl 0).symm
    have hXi : Integrable X P' := hX.integrable one_le_two
    have h0 : P[Y 0] = 0 := by
      rw [(hYl 0).integral_eq]
      simp only [Function.comp_def, f]
      rw [integral_div, integral_sub hXi (integrable_const _)]
      simp [m]
    have h1 : P[Y 0 ^ 2] = 1 := by
      have : (Y 0 ^ 2) = (fun x : ℝ => x^2) ∘ Y 0 := rfl
      rw [this, ((hYl 0).comp (by fun_prop : Measurable fun x : ℝ => x^2)).integral_eq]
      simp only [Function.comp_def, f, div_pow]
      rw [integral_div, ← variance_eq_integral hXm, ← hσ2, div_self (by positivity)]
    have clt := tendstoInDistribution_inv_sqrt_mul_sum hZ h0 h1 hYi hYid
    refine clt.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
    simp only [Y, f, Function.comp_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hn'.le]

/-- Lines 543–545: the weak law, obtained from the CLT by Slutsky's lemma
(product of the normalized sum with the deterministic `σ/√n → 0`), under the
CLT hypotheses. Convergence in probability is given both in Mathlib's form and
in the course form `P(|Xₙ̄ - m| ≥ δ) → 0`. -/
theorem source_iid_weak_law_from_clt (P : Measure Ω) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (X : Ω' → ℝ) (Xs : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (Xs k))
    (hX : MemLp X 2 P') (hi : iIndepFun Xs P) (hl : ∀ k, IdentDistrib (Xs k) X P P')
    (hv : 0 < Var[X; P']) :
    let A := fun (n : ℕ) ω => (∑ k ∈ range n, Xs k ω) / n
    TendstoInMeasure P A atTop (fun _ => ∫ z, X z ∂P') ∧
    SourceProbabilityConverges P A (fun _ => ∫ z, X z ∂P') := by
  intro A
  set m := ∫ z, X z ∂P'
  set σ := Real.sqrt (Var[X; P'])
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  let μ := gaussianReal 0 1
  have law : HasLaw id μ μ := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have clt := (source_iid_central_limit P P' X Xs hX hi hl hv μ id law).2.2
  let b : ℕ → ℝ := fun n => σ / Real.sqrt n
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hbp : TendstoInMeasure P (fun n _ => b n) atTop (fun _ => (0:ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => hb)
  have sl := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun xy : ℝ × ℝ => xy.1 * xy.2) (by fun_prop) hbp (fun _ => aemeasurable_const)
  let W := fun (n : ℕ) ω => Real.sqrt n / σ * (A n ω - m) * b n
  have identity (n : ℕ) (hn : 1 ≤ n) (ω : Ω) : W n ω = A n ω - m := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
    simp only [W, b]; field_simp
  have hW : TendstoInDistribution W atTop (fun _ : Ω => (0:ℝ)) (fun _ => P) P := by
    have hh : TendstoInDistribution W atTop (fun _ : ℝ => (0:ℝ)) (fun _ => P) μ :=
      sl.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun x => mul_zero _)
    refine ⟨hh.forall_aemeasurable, aemeasurable_const, ?_⟩
    convert! hh.tendsto using 2; simp
  have hWm (n : ℕ) : Measurable (W n) := by
    have : Measurable (A n) := (Finset.measurable_sum _ fun k _ => hm k).div_const _
    exact ((this.sub_const m).const_mul _).mul_const _
  have pr := source_weak_to_probability_at_ae_constant (P := P) W (fun _ => 0) (c := 0)
    hWm EventuallyEq.rfl hW
  have hWi : TendstoInMeasure P W atTop (fun _ => (0:ℝ)) :=
    tendstoInMeasure_iff_measureReal_dist.mpr pr
  have hA : TendstoInMeasure P A atTop (fun _ => m) := by
    rw [tendstoInMeasure_iff_norm] at hWi ⊢
    intro ε hε
    refine (hWi ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_zero, identity n hn ω]
  refine ⟨hA, fun δ hδ => ?_⟩
  have h2 := tendstoInMeasure_iff_measureReal_dist.mp hA δ hδ
  simp only [Real.dist_eq] at h2
  exact h2

/-- Companion to lines 543–545 without any measurability hypothesis on the
copies (only `X ∈ L¹`): the weak law conclusion, here deduced from the almost
sure strong law rather than from Slutsky. -/
theorem source_iid_weak_law (P : Measure Ω) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (X : Ω' → ℝ) (Xs : ℕ → Ω → ℝ)
    (hX : Integrable X P') (hi : iIndepFun Xs P) (hl : ∀ k, IdentDistrib (Xs k) X P P') :
    let A := fun (n : ℕ) ω => (∑ k ∈ range n, Xs k ω) / n
    TendstoInMeasure P A atTop (fun _ => ∫ z, X z ∂P') ∧
    SourceProbabilityConverges P A (fun _ => ∫ z, X z ∂P') := by
  intro A
  have hint : ∀ k, Integrable (Xs k) P := fun k => (hl k).integrable_iff.mpr hX
  have hA : TendstoInMeasure P A atTop (fun _ => ∫ z, X z ∂P') :=
    tendstoInMeasure_of_tendsto_ae (fun n =>
      ((integrable_finsetSum _ fun k _ => hint k).div_const _).aestronglyMeasurable)
      (source_iid_strong_law_ae P P' X Xs hX hi hl)
  refine ⟨hA, fun δ hδ => ?_⟩
  have h2 := tendstoInMeasure_iff_measureReal_dist.mp hA δ hδ
  simp only [Real.dist_eq] at h2
  exact h2

end ProSto.Basics
