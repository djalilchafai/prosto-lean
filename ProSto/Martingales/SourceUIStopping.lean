import ProSto.Martingales.SourceClosedMartingales

/-!
# Optional stopping for uniformly integrable martingales (theorem `stoppingui`)

Source: `ch-martingales.tex`, lines 2337–2400 (inside the active `skipable`
box). `M_T` is `stoppingUIValue M M∞ T` (`M_T = M_∞` on `{T = ∞}`). Thin
endpoints over the accepted `StoppingUI*` modules (re-exported without their
extraneous `[MeasureSpace Ω]` instance), plus new proofs of:

* well-definedness of `M_T` (the a.s. limit `M_∞` exists and `M_T` does not
  depend, up to null sets, on the chosen version of `M_∞`);
* the source's decomposition of `E|M_T|` over `{T = n}`, `n ∈ ℕ ∪ {∞}`, with
  the conditional Jensen bound and the final value `E|M_∞| < ∞`;
* the decomposition of `E(1_A M_T)` over the same atoms, for `A ∈ ℱ_T`;
* `S ≤ T ⇒ ℱ_S ⊆ ℱ_T`.

Commented lines 2339–2340, 2344, 2348, 2359–2360, 2365–2376 are not formalized.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

open Classical

/-- Source lines 2338–2343: for a u.i. martingale, `M_T` makes sense for every
stopping time `T`, finite or not, with `M_T = M_∞` on `{T = ∞}`: the a.s. limit
`M_∞` exists (and is in `L¹`), and two a.s. limits give a.s. equal `M_T`. -/
theorem source_stoppingUI_value_well_defined
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hUI : UniformIntegrable M 1 μ) :
    (∃ L : Ω → ℝ, Integrable L μ ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
    ∀ L L' : Ω → ℝ,
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) →
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L' ω))) →
      ∀ T : Ω → WithTop ℕ, stoppingUIValue M L T =ᵐ[μ] stoppingUIValue M L' T := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hL, hAE, -⟩ := closedMartingale_source_limit_of_uniformIntegrable μ ℱ M hM hUI
    exact ⟨L, hL, hAE⟩
  · intro L L' h h' T
    filter_upwards [h, h'] with ω hω hω'
    have heq : L ω = L' ω := tendsto_nhds_unique hω hω'
    simp only [stoppingUIValue, heq]

/-- Source lines 2347–2364, theorem `stoppingui`: for a u.i. martingale and every
stopping time `T` (finite or not), `M_T ∈ L¹`, `M_T = E(M_∞ | ℱ_T)`,
`E(M_T) = E(M_∞) = E(M_n)` for all `n`; for stopping times `S ≤ T`,
`M_S = E(M_T | ℱ_S)`; for a nondecreasing sequence of stopping times `(T_n)`,
`(M_{T_n})` is an `(ℱ_{T_n})`-martingale. -/
theorem source_stoppingUI_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hUI : UniformIntegrable M 1 μ) :
    ∃ L : Ω → ℝ, Integrable L μ ∧ Measurable[⨆ n, ℱ n] L ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) ∧
      (∀ (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T),
        Integrable (stoppingUIValue M L T) μ ∧
        μ[L | hT.measurableSpace] =ᵐ[μ] stoppingUIValue M L T ∧
        (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, L ω ∂μ ∧
        ∀ n, (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, M n ω ∂μ) ∧
      (∀ (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S)
          (_hT : IsStoppingTime ℱ T), (∀ ω, S ω ≤ T ω) →
        μ[stoppingUIValue M L T | hS.measurableSpace] =ᵐ[μ]
          stoppingUIValue M L S) ∧
      (∀ (T : ℕ → Ω → WithTop ℕ) (hT : ∀ n, IsStoppingTime ℱ (T n))
          (hIncreasing : ∀ n ω, T n ω ≤ T (n + 1) ω),
        Martingale (fun n => stoppingUIValue M L (T n))
          (stoppingUISampledFiltration ℱ T hT hIncreasing) μ) := by
  let _ : MeasureSpace Ω := ⟨μ⟩
  exact stoppingUI_source_theorem μ ℱ M hM hUI

/-! ### Atoms `{T = n}`, `n ∈ ℕ ∪ {∞}` -/

theorem source_stopping_atom_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | T ω = n} := by
  have h := (hT.measurableSet_inter_eq_iff Set.univ n).mp
    (MeasurableSet.univ.inter (hT.measurableSet_eq' n))
  simpa using h

theorem source_stopping_top_atom_eq {Ω : Type*} (T : Ω → WithTop ℕ) :
    {ω | T ω = ⊤} = (⋃ n : ℕ, {ω | T ω = n})ᶜ := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  cases T ω with
  | top => simp
  | coe k => simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]; exact ⟨k, rfl⟩

theorem source_stopping_atoms_disjoint {Ω : Type*} (T : Ω → WithTop ℕ) :
    Pairwise (Function.onFun Disjoint (fun n : ℕ => ({ω | T ω = (n : WithTop ℕ)} : Set Ω))) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun ω h1 h2 => hij ?_
  simp only [Set.mem_setOf_eq] at h1 h2
  rw [h1] at h2
  exact_mod_cast h2

theorem source_stopping_lintegral_atoms {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂μ) =
      (∑' n : ℕ, ∫⁻ ω in {ω | T ω = n}, f ω ∂μ) + ∫⁻ ω in {ω | T ω = ⊤}, f ω ∂μ := by
  have hE : ∀ n : ℕ, MeasurableSet {ω | T ω = n} := fun n =>
    ℱ.le n _ (source_stopping_atom_measurable ℱ T hT n)
  have hTop : MeasurableSet {ω | T ω = ⊤} := by
    rw [source_stopping_top_atom_eq]; exact (MeasurableSet.iUnion hE).compl
  rw [← lintegral_add_compl f hTop, add_comm, source_stopping_top_atom_eq, compl_compl,
    lintegral_iUnion hE (source_stopping_atoms_disjoint T)]

/-- Source lines 2380–2387: decomposing according to `T`,
`E|M_T| = ∑_{n ∈ ℕ∪{∞}} E(1_{T=n} |E(M_∞|ℱ_n)|)
  ≤ ∑_{n ∈ ℕ∪{∞}} E(1_{T=n} E(|M_∞| | ℱ_n)) = E|M_∞| < ∞`
(the `n = ∞` term being `E(1_{T=∞}|M_∞|)`), where `M_n = E(M_∞|ℱ_n)`. -/
theorem source_stoppingUI_abs_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (L : Ω → ℝ) (hL : Integrable L μ)
    (hClosed : ∀ n, μ[L | ℱ n] =ᵐ[μ] M n)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    (∫⁻ ω, ‖stoppingUIValue M L T ω‖ₑ ∂μ) =
        (∑' n : ℕ, ∫⁻ ω in {ω | T ω = n}, ‖μ[L | ℱ n] ω‖ₑ ∂μ) +
          ∫⁻ ω in {ω | T ω = ⊤}, ‖L ω‖ₑ ∂μ ∧
    (∑' n : ℕ, ∫⁻ ω in {ω | T ω = n}, ‖μ[L | ℱ n] ω‖ₑ ∂μ) +
          ∫⁻ ω in {ω | T ω = ⊤}, ‖L ω‖ₑ ∂μ ≤
        (∑' n : ℕ, ∫⁻ ω in {ω | T ω = n},
          ENNReal.ofReal (μ[fun ω => |L ω| | ℱ n] ω) ∂μ) +
          ∫⁻ ω in {ω | T ω = ⊤}, ‖L ω‖ₑ ∂μ ∧
    (∑' n : ℕ, ∫⁻ ω in {ω | T ω = n},
          ENNReal.ofReal (μ[fun ω => |L ω| | ℱ n] ω) ∂μ) +
          ∫⁻ ω in {ω | T ω = ⊤}, ‖L ω‖ₑ ∂μ = ∫⁻ ω, ‖L ω‖ₑ ∂μ ∧
    (∫⁻ ω, ‖L ω‖ₑ ∂μ) < ⊤ := by
  have hEn := source_stopping_atom_measurable ℱ T hT
  have hE : ∀ n : ℕ, MeasurableSet {ω | T ω = n} := fun n => ℱ.le n _ (hEn n)
  refine ⟨?_, ?_, ?_, hL.2⟩
  · rw [source_stopping_lintegral_atoms μ ℱ T hT]
    congr 1
    · refine tsum_congr fun n => ?_
      refine lintegral_congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' (hE n)]
      filter_upwards [hClosed n] with ω h hω
      have hv : stoppingUIValue M L T ω = M n ω := by
        simp only [stoppingUIValue, hω]
        change M (WithTop.untopD 0 (n : WithTop ℕ)) ω = M n ω
        rfl
      rw [hv, h]
    · have hTop : MeasurableSet {ω | T ω = ⊤} := by
        rw [source_stopping_top_atom_eq]; exact (MeasurableSet.iUnion hE).compl
      refine lintegral_congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' hTop]
      filter_upwards with ω hω
      simp only [stoppingUIValue, hω, if_true]
  · refine add_le_add (ENNReal.tsum_le_tsum fun n => lintegral_mono_ae ?_) le_rfl
    filter_upwards [ae_restrict_of_ae (abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ n) L)]
      with ω h
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h
  · rw [source_stopping_lintegral_atoms μ ℱ T hT (fun ω => ‖L ω‖ₑ)]
    congr 1
    refine tsum_congr fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (Eventually.of_forall fun ω => abs_nonneg (L ω)))),
      setIntegral_condExp (ℱ.le n) hL.abs (hEn n),
      ofReal_integral_eq_lintegral_ofReal hL.abs.integrableOn
      (ae_restrict_of_ae (Eventually.of_forall fun ω => abs_nonneg (L ω)))]
    simp only [Real.enorm_eq_ofReal_abs]

theorem source_stopping_setIntegral_atoms {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (f : Ω → ℝ) (hf : Integrable f μ) (A : Set Ω) (hA : MeasurableSet A) :
    (∫ ω in A, f ω ∂μ) =
      (∑' n : ℕ, ∫ ω in A ∩ {ω | T ω = n}, f ω ∂μ) + ∫ ω in A ∩ {ω | T ω = ⊤}, f ω ∂μ := by
  have hE : ∀ n : ℕ, MeasurableSet {ω | T ω = n} := fun n =>
    ℱ.le n _ (source_stopping_atom_measurable ℱ T hT n)
  have hTop : MeasurableSet {ω | T ω = ⊤} := by
    rw [source_stopping_top_atom_eq]; exact (MeasurableSet.iUnion hE).compl
  have hsplit : A = (⋃ n : ℕ, A ∩ {ω | T ω = n}) ∪ (A ∩ {ω | T ω = ⊤}) := by
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hω
      cases h : T ω with
      | top => exact Or.inr ⟨hω, rfl⟩
      | coe k => exact Or.inl ⟨k, hω, rfl⟩
    · rintro (⟨_, hω, _⟩ | ⟨hω, _⟩) <;> exact hω
  have hdisj : Disjoint (⋃ n : ℕ, A ∩ {ω | T ω = n}) (A ∩ {ω | T ω = ⊤}) := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    obtain ⟨n, -, hn⟩ := Set.mem_iUnion.mp h1
    simp only [Set.mem_setOf_eq] at hn
    have : T ω = ⊤ := h2.2
    rw [hn] at this
    exact WithTop.coe_ne_top this
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj (hA.inter hTop) hf.integrableOn hf.integrableOn,
    integral_iUnion (fun n => hA.inter (hE n))
      (fun i j hij => Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (source_stopping_atoms_disjoint T hij)) hf.integrableOn]

/-- Source lines 2388–2398: for `A ∈ ℱ_T`, `A ∩ {T = n} ∈ ℱ_n`, and
`E(1_A M_T) = ∑_{n∈ℕ∪{∞}} E(1_{A∩{T=n}} M_n)
  = ∑_{n∈ℕ∪{∞}} E(1_{A∩{T=n}} E(M_∞|ℱ_n)) = E(1_A M_∞)`
(the `n = ∞` term involving `M_∞` itself), where `M_n = E(M_∞|ℱ_n)`. -/
theorem source_stoppingUI_setIntegral_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (L : Ω → ℝ) (hL : Integrable L μ)
    (hClosed : ∀ n, μ[L | ℱ n] =ᵐ[μ] M n)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hInt : Integrable (stoppingUIValue M L T) μ)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) :
    (∫ ω in A, stoppingUIValue M L T ω ∂μ) =
        (∑' n : ℕ, ∫ ω in A ∩ {ω | T ω = n}, stoppingUIValue M L T ω ∂μ) +
          ∫ ω in A ∩ {ω | T ω = ⊤}, stoppingUIValue M L T ω ∂μ ∧
    (∀ n : ℕ, MeasurableSet[ℱ n] (A ∩ {ω | T ω = n}) ∧
      (∫ ω in A ∩ {ω | T ω = n}, stoppingUIValue M L T ω ∂μ) =
        ∫ ω in A ∩ {ω | T ω = n}, M n ω ∂μ ∧
      (∫ ω in A ∩ {ω | T ω = n}, M n ω ∂μ) =
        ∫ ω in A ∩ {ω | T ω = n}, μ[L | ℱ n] ω ∂μ ∧
      (∫ ω in A ∩ {ω | T ω = n}, μ[L | ℱ n] ω ∂μ) =
        ∫ ω in A ∩ {ω | T ω = n}, L ω ∂μ) ∧
    (∫ ω in A ∩ {ω | T ω = ⊤}, stoppingUIValue M L T ω ∂μ) =
        ∫ ω in A ∩ {ω | T ω = ⊤}, L ω ∂μ ∧
    (∑' n : ℕ, ∫ ω in A ∩ {ω | T ω = n}, L ω ∂μ) +
        ∫ ω in A ∩ {ω | T ω = ⊤}, L ω ∂μ = ∫ ω in A, L ω ∂μ := by
  have hAm : MeasurableSet A := hT.measurableSpace_le A hA
  have hE : ∀ n : ℕ, MeasurableSet {ω | T ω = n} := fun n =>
    ℱ.le n _ (source_stopping_atom_measurable ℱ T hT n)
  have hTop : MeasurableSet {ω | T ω = ⊤} := by
    rw [source_stopping_top_atom_eq]; exact (MeasurableSet.iUnion hE).compl
  refine ⟨source_stopping_setIntegral_atoms μ ℱ T hT _ hInt A hAm, fun n => ?_, ?_,
    (source_stopping_setIntegral_atoms μ ℱ T hT L hL A hAm).symm⟩
  · have hB : MeasurableSet[ℱ n] (A ∩ {ω | T ω = n}) := by
      simpa using (hT.measurableSet_inter_eq_iff A n).mp (hA.inter (hT.measurableSet_eq' n))
    have hBm : MeasurableSet (A ∩ {ω | T ω = n}) := ℱ.le n _ hB
    refine ⟨hB, ?_, ?_, setIntegral_condExp (ℱ.le n) hL hB⟩
    · refine setIntegral_congr_ae hBm (Eventually.of_forall fun ω hω => ?_)
      have hω' : T ω = n := hω.2
      simp only [stoppingUIValue, hω']
      change M (WithTop.untopD 0 (n : WithTop ℕ)) ω = M n ω
      rfl
    · exact setIntegral_congr_ae hBm ((hClosed n).mono fun ω h _ => h.symm)
  · refine setIntegral_congr_ae (hAm.inter hTop) (Eventually.of_forall fun ω hω => ?_)
    have hω' : T ω = ⊤ := hω.2
    simp only [stoppingUIValue, hω', if_true]

/-- Source lines 2399–2400: `S ≤ T` gives `ℱ_S ⊆ ℱ_T`, whence
`M_S = E(M_∞|ℱ_S) = E(E(M_∞|ℱ_T)|ℱ_S) = E(M_T|ℱ_S)`. -/
theorem source_stoppingUI_tower
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hUI : UniformIntegrable M 1 μ)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hST : ∀ ω, S ω ≤ T ω) :
    hS.measurableSpace ≤ hT.measurableSpace ∧
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      stoppingUIValue M L S =ᵐ[μ] μ[L | hS.measurableSpace] ∧
      μ[L | hS.measurableSpace] =ᵐ[μ] μ[μ[L | hT.measurableSpace] | hS.measurableSpace] ∧
      μ[μ[L | hT.measurableSpace] | hS.measurableSpace] =ᵐ[μ]
        μ[stoppingUIValue M L T | hS.measurableSpace] ∧
      μ[stoppingUIValue M L T | hS.measurableSpace] =ᵐ[μ] stoppingUIValue M L S := by
  have hle : hS.measurableSpace ≤ hT.measurableSpace := hS.measurableSpace_mono hT hST
  obtain ⟨L, hL, -, hAE, -, hstop, htower, -⟩ := source_stoppingUI_theorem μ ℱ M hM hUI
  refine ⟨hle, L, hL, hAE, ((hstop S hS).2.1).symm, ?_, ?_, htower S T hS hT hST⟩
  · exact (condExp_condExp_of_le hle hT.measurableSpace_le).symm
  · exact condExp_congr_ae (hstop T hT).2.1

end ProSto.Martingales
