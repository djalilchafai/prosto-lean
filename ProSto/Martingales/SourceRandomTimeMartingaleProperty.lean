import ProSto.Martingales.RandomStoppingFullSourceTheorem
import ProSto.Martingales.SourceTwoStopOptionalOrder

/-!
# Theorem “Extension de la propriété de martingale à des temps aléatoires”

Source: `ch-martingales.tex:1289–1340`: the statement, the three remarks
(characterisation by increasing bounded stopping sequences, expectation
identity, sub/supermartingale version) and the three steps of the proof.
Stopping times are original `WithTop ℕ` stopping times; the hypotheses (ii)
of the Doob stopping theorem are the accepted predicate
`SourceDoobStoppingAlternative` (bounded a.s.; finite a.s. with `M^T` u.i.;
integrable time with bounded conditional oscillations). The order `S ≤ T` is
assumed only almost surely where the proof allows it.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private theorem untopD_natCast (d m : ℕ) : WithTop.untopD d (m : WithTop ℕ) = m := rfl

theorem source_stoppedProcess_of_le_time (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω)
    (h : (n : WithTop ℕ) ≤ T ω) : stoppedProcess M T n ω = M n ω := by
  unfold stoppedProcess; rw [min_eq_left (show WithTop.some n ≤ T ω from h)]; rfl

theorem source_stoppedProcess_of_time_le (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω)
    (h : T ω ≤ n) : stoppedProcess M T n ω = stoppedValue M T ω := by
  unfold stoppedProcess stoppedValue; rw [min_eq_right (show T ω ≤ WithTop.some n from h)]

/-! ## Statement, lines 1290–1294 -/

/-- Lines 1290–1294: for a martingale and stopping times `S ≤ T` both
satisfying one of the hypotheses (ii) of the Doob stopping theorem,
`E(M_T | ℱ_S) = M_S` (with integrability of both stopped values). -/
theorem source_random_time_martingale (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSa : SourceDoobStoppingAlternative μ ℱ M S)
    (hTa : SourceDoobStoppingAlternative μ ℱ M T) :
    Integrable (stoppedValue M S) μ ∧ Integrable (stoppedValue M T) μ ∧
      μ[stoppedValue M T | hS.measurableSpace] =ᵐ[μ] stoppedValue M S :=
  randomStopping_full_source_theorem μ ℱ M hM S T hS hT hST hSa hTa

/-! ## Remarks, lines 1298–1308 -/

/-- The filtration `(ℱ_{T_n})` of an increasing sequence of stopping times. -/
def sourceStoppedSequenceFiltration (ℱ : Filtration ℕ mΩ) (T : ℕ → Ω → WithTop ℕ)
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ ω, Monotone fun n => T n ω) :
    Filtration ℕ mΩ where
  seq n := (hT n).measurableSpace
  mono' i j hij := (hT i).measurableSpace_mono (hT j) fun ω => hmono ω hij
  le' n := (hT n).measurableSpace_le

/-- Lines 1298–1303: `M` is a martingale iff for every increasing sequence of
bounded stopping times `(T_n)`, `(M_{T_n})` is a martingale for `(ℱ_{T_n})`.
Necessity uses the theorem; sufficiency uses `T_n ≡ n`, for which
`ℱ_{T_n} = ℱ_n`. -/
theorem source_martingale_iff_increasing_bounded_stops (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    Martingale M ℱ μ ↔
      ∀ (T : ℕ → Ω → WithTop ℕ) (hT : ∀ n, IsStoppingTime ℱ (T n))
        (hmono : ∀ ω, Monotone fun n => T n ω), (∀ n, ∃ N : ℕ, ∀ ω, T n ω ≤ N) →
        Martingale (fun n => stoppedValue M (T n))
          (sourceStoppedSequenceFiltration ℱ T hT hmono) μ := by
  constructor
  · intro hM T hT hmono hb
    have halt : ∀ n, SourceDoobStoppingAlternative μ ℱ M (T n) := fun n => by
      obtain ⟨N, hN⟩ := hb n
      exact Or.inl ⟨N, Eventually.of_forall hN⟩
    refine ⟨fun n => ?_, fun i j hij => ?_⟩
    · exact (measurable_stoppedValue hM.stronglyAdapted.isStronglyProgressive_of_discrete
        (hT n)).stronglyMeasurable
    · exact (source_random_time_martingale μ ℱ M hM (T i) (T j) (hT i) (hT j)
        (Eventually.of_forall fun ω => hmono ω hij) (halt i) (halt j)).2.2
  · intro h
    let T : ℕ → Ω → WithTop ℕ := fun n _ => n
    have hT : ∀ n, IsStoppingTime ℱ (T n) := fun n => isStoppingTime_const ℱ n
    have hmono : ∀ ω, Monotone fun n => T n ω := fun ω a b hab => by
      simp only [T]; exact_mod_cast hab
    have hm := h T hT hmono fun n => ⟨n, fun ω => le_rfl⟩
    have hF : sourceStoppedSequenceFiltration ℱ T hT hmono = ℱ := by
      ext1; funext n
      exact IsStoppingTime.measurableSpace_const ℱ n
    rw [hF] at hm
    exact hm

/-- Line 1304: taking expectations gives `E(M_T) = E(M_S)`. -/
theorem source_random_time_expectation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSa : SourceDoobStoppingAlternative μ ℱ M S)
    (hTa : SourceDoobStoppingAlternative μ ℱ M T) :
    ∫ ω, stoppedValue M T ω ∂μ = ∫ ω, stoppedValue M S ω ∂μ := by
  obtain ⟨_, _, hc⟩ := source_random_time_martingale μ ℱ M hM S T hS hT hST hSa hTa
  rw [← integral_condExp hS.measurableSpace_le, integral_congr_ae hc]

/-- Set-integral comparison on a sub-sigma algebra gives a conditional
expectation comparison. -/
theorem source_le_condExp_of_setIntegral_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (f g : Ω → ℝ) (hfm : StronglyMeasurable[m] f)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s, MeasurableSet[m] s → ∫ ω in s, f ω ∂μ ≤ ∫ ω in s, g ω ∂μ) :
    f ≤ᵐ[μ] μ[g | m] := by
  suffices 0 ≤ᵐ[μ.trim hm] μ[g | m] - f by
    exact ae_le_of_ae_le_trim (this.mono fun x hx => by
      simpa [sub_nonneg] using hx)
  refine ae_nonneg_of_forall_setIntegral_nonneg
    ((integrable_condExp.sub hf).trim _ (stronglyMeasurable_condExp.sub hfm))
      fun s hs _ => ?_
  rw [← setIntegral_trim _ (stronglyMeasurable_condExp.sub hfm) hs,
    integral_sub' integrable_condExp.integrableOn hf.integrableOn, sub_nonneg,
    setIntegral_condExp hm hg hs]
  exact h s hs

open Classical in
/-- The stopping time equal to `S` on `A ∈ ℱ_S` and to `T` off `A`. -/
def sourceSplitTime (A : Set Ω) (S T : Ω → WithTop ℕ) : Ω → WithTop ℕ :=
  fun ω => if ω ∈ A then S ω else T ω

theorem sourceSplitTime_isStoppingTime (ℱ : Filtration ℕ mΩ) (S T : Ω → WithTop ℕ)
    (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T) (hle : ∀ ω, S ω ≤ T ω)
    (A : Set Ω) (hA : MeasurableSet[hS.measurableSpace] A) :
    IsStoppingTime ℱ (sourceSplitTime A S T) := by
  classical
  intro n
  have hAc : MeasurableSet[hT.measurableSpace] Aᶜ :=
    hS.measurableSpace_mono hT hle _ hA.compl
  have : {ω | sourceSplitTime A S T ω ≤ n} =
      (A ∩ {ω | S ω ≤ n}) ∪ (Aᶜ ∩ {ω | T ω ≤ n}) := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [sourceSplitTime, hω]
  change MeasurableSet[ℱ n] {ω | sourceSplitTime A S T ω ≤ n}
  rw [this]
  exact (hA.2 n).union (hAc.2 n)

/-- Lines 1306–1308: the submartingale and supermartingale versions,
`E(X_T | ℱ_S) ≥ X_S` and `E(X_T | ℱ_S) ≤ X_S`, for stopping times `S ≤ T`
where `T` satisfies one of the hypotheses (ii) (no hypothesis on `S` is
needed beyond `S ≤ T`). -/
theorem source_random_time_sub_super (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hle : ∀ ω, S ω ≤ T ω) (hTa : SourceDoobStoppingAlternative μ ℱ X T) :
    (Submartingale X ℱ μ → Integrable (stoppedValue X S) μ ∧ Integrable (stoppedValue X T) μ ∧
      stoppedValue X S ≤ᵐ[μ] μ[stoppedValue X T | hS.measurableSpace]) ∧
    (Supermartingale X ℱ μ → Integrable (stoppedValue X S) μ ∧ Integrable (stoppedValue X T) μ ∧
      μ[stoppedValue X T | hS.measurableSpace] ≤ᵐ[μ] stoppedValue X S) := by
  classical
  have hsplit_val (A : Set Ω) : stoppedValue X (sourceSplitTime A S T) =
      A.piecewise (stoppedValue X S) (stoppedValue X T) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [stoppedValue, sourceSplitTime, hω]
  have key (hx : StronglyAdapted ℱ X) (hS_int : Integrable (stoppedValue X S) μ)
      (hT_int : Integrable (stoppedValue X T) μ) (A : Set Ω)
      (hA : MeasurableSet[hS.measurableSpace] A) :
      ∫ ω, stoppedValue X (sourceSplitTime A S T) ω ∂μ =
        (∫ ω in A, stoppedValue X S ω ∂μ) + ∫ ω in Aᶜ, stoppedValue X T ω ∂μ ∧
      ∫ ω, stoppedValue X T ω ∂μ =
        (∫ ω in A, stoppedValue X T ω ∂μ) + ∫ ω in Aᶜ, stoppedValue X T ω ∂μ := by
    have hAm : MeasurableSet A := hS.measurableSpace_le _ hA
    refine ⟨?_, (integral_add_compl hAm hT_int).symm⟩
    rw [hsplit_val, integral_piecewise hAm hS_int.integrableOn hT_int.integrableOn]
  have hSm (hx : StronglyAdapted ℱ X) : StronglyMeasurable[hS.measurableSpace] (stoppedValue X S) :=
    (measurable_stoppedValue hx.isStronglyProgressive_of_discrete hS).stronglyMeasurable
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hSi, hTi, _⟩ := (source_two_stop_optional_order S T hS hT
      (Eventually.of_forall hle) hTa).1 hx
    refine ⟨hSi, hTi, source_le_condExp_of_setIntegral_le μ _ hS.measurableSpace_le _ _
      (hSm hx.stronglyAdapted) hSi hTi fun A hA => ?_⟩
    have hR := sourceSplitTime_isStoppingTime ℱ S T hS hT hle A hA
    have hRle : ∀ᵐ ω ∂μ, sourceSplitTime A S T ω ≤ T ω := Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ A <;> simp [sourceSplitTime, hω, hle ω]
    obtain ⟨_, _, hineq⟩ := (source_two_stop_optional_order (P := μ) (F := ℱ)
      (sourceSplitTime A S T) T hR hT hRle hTa).1 hx
    obtain ⟨h1, h2⟩ := key hx.stronglyAdapted hSi hTi A hA
    rw [h1, h2] at hineq
    linarith
  · obtain ⟨hSi, hTi, _⟩ := (source_two_stop_optional_order S T hS hT
      (Eventually.of_forall hle) hTa).2.1 hx
    refine ⟨hSi, hTi, ?_⟩
    have hneg := source_le_condExp_of_setIntegral_le μ _ hS.measurableSpace_le
      (-stoppedValue X S) (-stoppedValue X T) (hSm hx.stronglyAdapted).neg hSi.neg hTi.neg
      fun A hA => by
        have hR := sourceSplitTime_isStoppingTime ℱ S T hS hT hle A hA
        have hRle : ∀ᵐ ω ∂μ, sourceSplitTime A S T ω ≤ T ω := Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ A <;> simp [sourceSplitTime, hω, hle ω]
        obtain ⟨_, _, hineq⟩ := (source_two_stop_optional_order (P := μ) (F := ℱ)
          (sourceSplitTime A S T) T hR hT hRle hTa).2.1 hx
        obtain ⟨h1, h2⟩ := key hx.stronglyAdapted hSi hTi A hA
        rw [h1, h2] at hineq
        simp only [Pi.neg_apply, integral_neg]
        linarith
    filter_upwards [hneg, condExp_neg (stoppedValue X T) (m := hS.measurableSpace) (μ := μ)]
      with ω h1 h2
    simp only [Pi.neg_apply] at h1 h2
    linarith

/-! ## Proof, lines 1312–1340 -/

/-- Partition of an event along the values of a time bounded by `N`. -/
theorem source_setIntegral_partition (μ : Measure Ω) (S : Ω → WithTop ℕ)
    (hSm : ∀ n : ℕ, MeasurableSet {ω | S ω = n}) (N : ℕ) (hSN : ∀ᵐ ω ∂μ, S ω ≤ N)
    (A : Set Ω) (hA : MeasurableSet A) (f : Ω → ℝ) (hf : Integrable f μ) :
    ∫ ω in A, f ω ∂μ = ∑ n ∈ Finset.range (N + 1), ∫ ω in A ∩ {ω | S ω = n}, f ω ∂μ := by
  have hae : A =ᵐ[μ] ⋃ n ∈ Finset.range (N + 1), A ∩ {ω | S ω = n} := by
    filter_upwards [hSN] with ω hω
    apply propext
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_range, exists_prop]
    constructor
    · intro hA
      cases hs : S ω with
      | top => rw [hs] at hω; simp at hω
      | coe k =>
        rw [hs] at hω
        exact ⟨k, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp hω), hA, rfl⟩
    · rintro ⟨_, _, hA, _⟩; exact hA
  rw [setIntegral_congr_set hae, integral_biUnion_finset _ (fun n _ => hA.inter (hSm n))
    (fun i _ j _ hij => ?_) (fun n _ => hf.integrableOn)]
  exact Set.disjoint_left.mpr fun ω h1 h2 => hij (by
    have := h1.2.symm.trans h2.2; exact_mod_cast this)

/-- Lines 1312–1326, the bounded case: if `T ≤ N` a.s. then `S ≤ N` a.s.;
`E(M_T | ℱₙ) = M_{n∧T}` for `n ≤ N` (as `M^T` is a martingale and
`M_T = M_{N∧T}`); and for `A ∈ ℱ_S` the three equalities of the display hold. -/
theorem source_random_time_bounded_display (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω) (N : ℕ) (hTN : ∀ᵐ ω ∂μ, T ω ≤ N)
    (A : Set Ω) (hA : MeasurableSet[hS.measurableSpace] A) :
    (∀ᵐ ω ∂μ, S ω ≤ N) ∧
    Martingale (stoppedProcess M T) ℱ μ ∧ stoppedValue M T =ᵐ[μ] stoppedProcess M T N ∧
    (∀ n ≤ N, μ[stoppedValue M T | ℱ n] =ᵐ[μ] stoppedProcess M T n) ∧
    ∫ ω in A, stoppedValue M T ω ∂μ =
      ∑ n ∈ Finset.range (N + 1), ∫ ω in A ∩ {ω | S ω = n}, μ[stoppedValue M T | ℱ n] ω ∂μ ∧
    ∑ n ∈ Finset.range (N + 1), ∫ ω in A ∩ {ω | S ω = n}, μ[stoppedValue M T | ℱ n] ω ∂μ =
      ∑ n ∈ Finset.range (N + 1), ∫ ω in A ∩ {ω | S ω = n}, stoppedProcess M T n ω ∂μ ∧
    ∑ n ∈ Finset.range (N + 1), ∫ ω in A ∩ {ω | S ω = n}, stoppedProcess M T n ω ∂μ =
      ∫ ω in A, stoppedValue M S ω ∂μ := by
  have hSN : ∀ᵐ ω ∂μ, S ω ≤ N := by
    filter_upwards [hST, hTN] with ω h1 h2; exact h1.trans h2
  have hMT : Martingale (stoppedProcess M T) ℱ μ :=
    ((doobStopping_full_source_theorem μ ℱ M T hT).1 hM).1
  have hterm : stoppedValue M T =ᵐ[μ] stoppedProcess M T N := by
    filter_upwards [hTN] with ω hω
    exact (source_stoppedProcess_of_time_le M T N ω hω).symm
  have hTi : Integrable (stoppedValue M T) μ := (hMT.integrable N).congr hterm.symm
  have hcond : ∀ n ≤ N, μ[stoppedValue M T | ℱ n] =ᵐ[μ] stoppedProcess M T n := fun n hn =>
    (condExp_congr_ae hterm).trans (hMT.condExp_ae_eq hn)
  have hSm : ∀ n : ℕ, MeasurableSet {ω | S ω = n} := fun n =>
    ℱ.le n _ (hS.measurableSet_eq_of_countable n)
  have hAm : MeasurableSet A := hS.measurableSpace_le _ hA
  have hAn : ∀ n : ℕ, MeasurableSet[ℱ n] (A ∩ {ω | S ω = n}) := fun n =>
    (hS.measurableSet_inter_eq_iff A n).mp (hA.inter (hS.measurableSet_eq' n))
  have hSi : Integrable (stoppedValue M S) μ := by
    have hMS : Martingale (stoppedProcess M S) ℱ μ :=
      ((doobStopping_full_source_theorem μ ℱ M S hS).1 hM).1
    refine (hMS.integrable N).congr ?_
    filter_upwards [hSN] with ω hω
    exact source_stoppedProcess_of_time_le M S N ω hω
  refine ⟨hSN, hMT, hterm, hcond, ?_, ?_, ?_⟩
  · rw [source_setIntegral_partition μ S hSm N hSN A hAm _ hTi]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (setIntegral_condExp (ℱ.le n) hTi (hAn n)).symm
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact setIntegral_congr_ae (hAm.inter (hSm n)) ((hcond n hnN).mono fun ω h _ => h)
  · rw [source_setIntegral_partition μ S hSm N hSN A hAm _ hSi]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine setIntegral_congr_ae (hAm.inter (hSm n)) ?_
    filter_upwards [hST] with ω hle hω
    have hSn : S ω = n := hω.2
    rw [source_stoppedProcess_of_le_time M T n ω (hSn ▸ hle)]
    simp only [stoppedValue, hSn, WithTop.untopA, untopD_natCast]

/-- Lines 1328–1335, the u.i. case: for `A ∈ ℱ_S`, `A_N = A ∩ {S ≤ N} ∈ ℱ_{S∧N}`;
the bounded case gives `E(1_{A_N} M_{T∧N}) = E(1_{A_N} M_{S∧N})`;
`1_{A_N} → 1_A` a.s.; `M_{T∧N} → M_T` and `M_{S∧N} → M_S` in `L¹`; and in the
limit `E(1_A M_T) = E(1_A M_S)`. -/
theorem source_random_time_ui_step (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSf : ∀ᵐ ω ∂μ, S ω ≠ ⊤) (hTf : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hSui : UniformIntegrable (stoppedProcess M S) 1 μ)
    (hTui : UniformIntegrable (stoppedProcess M T) 1 μ)
    (A : Set Ω) (hA : MeasurableSet[hS.measurableSpace] A) :
    (∀ N : ℕ, MeasurableSet[(hS.min_const N).measurableSpace] (A ∩ {ω | S ω ≤ N})) ∧
    (∀ N : ℕ, ∫ ω in A ∩ {ω | S ω ≤ N}, stoppedProcess M T N ω ∂μ =
      ∫ ω in A ∩ {ω | S ω ≤ N}, stoppedProcess M S N ω ∂μ) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (A ∩ {ω | S ω ≤ N}).indicator (fun _ => (1 : ℝ)) ω)
      atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) ω))) ∧
    Tendsto (fun N => eLpNorm (stoppedProcess M T N - stoppedValue M T) 1 μ) atTop (𝓝 0) ∧
    Tendsto (fun N => eLpNorm (stoppedProcess M S N - stoppedValue M S) 1 μ) atTop (𝓝 0) ∧
    ∫ ω in A, stoppedValue M T ω ∂μ = ∫ ω in A, stoppedValue M S ω ∂μ := by
  refine ⟨fun N => ?_, fun N => ?_, ?_, (source_stopping_uniformIntegrable_limit μ M T hTf hTui).2.1,
    (source_stopping_uniformIntegrable_limit μ M S hSf hSui).2.1, ?_⟩
  · -- `A_N ∈ ℱ_{S∧N}`
    have hAN : MeasurableSet[hS.measurableSpace] (A ∩ {ω | S ω ≤ N}) :=
      hA.inter (hS.measurableSet_le' N)
    refine ⟨hAN.1, fun n => ?_⟩
    have : A ∩ {ω | S ω ≤ N} ∩ {ω | min (S ω) (N : WithTop ℕ) ≤ n} =
        A ∩ {ω | S ω ≤ N} ∩ {ω | S ω ≤ n} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, min_le_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
        · exact ⟨⟨h1, h2⟩, h3⟩
        · exact ⟨⟨h1, h2⟩, h2.trans h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, Or.inl h3⟩
    change MeasurableSet[ℱ n] (A ∩ {ω | S ω ≤ N} ∩ {ω | min (S ω) (N : WithTop ℕ) ≤ n})
    rw [this]
    exact hAN.2 n
  · -- the bounded case applied to `S∧N ≤ T∧N ≤ N`
    have hSN := hS.min_const N
    have hTN := hT.min_const N
    have hb : ∀ R : Ω → WithTop ℕ, SourceDoobStoppingAlternative μ ℱ M
        (fun ω => min (R ω) (N : WithTop ℕ)) := fun R =>
      Or.inl ⟨N, Eventually.of_forall fun ω => min_le_right _ _⟩
    obtain ⟨hSi, hTi, hc⟩ := source_random_time_martingale μ ℱ M hM _ _ hSN hTN
      (hST.mono fun ω h => min_le_min_right _ h) (hb S) (hb T)
    have hAN : MeasurableSet[hSN.measurableSpace] (A ∩ {ω | S ω ≤ N}) := by
      have hAN' : MeasurableSet[hS.measurableSpace] (A ∩ {ω | S ω ≤ N}) :=
        hA.inter (hS.measurableSet_le' N)
      refine ⟨hAN'.1, fun n => ?_⟩
      have : A ∩ {ω | S ω ≤ N} ∩ {ω | min (S ω) (N : WithTop ℕ) ≤ n} =
          A ∩ {ω | S ω ≤ N} ∩ {ω | S ω ≤ n} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, min_le_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
          · exact ⟨⟨h1, h2⟩, h3⟩
          · exact ⟨⟨h1, h2⟩, h2.trans h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, Or.inl h3⟩
      change MeasurableSet[ℱ n] (A ∩ {ω | S ω ≤ N} ∩ {ω | min (S ω) (N : WithTop ℕ) ≤ n})
      rw [this]; exact hAN'.2 n
    have hval : ∀ R : Ω → WithTop ℕ, stoppedValue M (fun ω => min (R ω) (N : WithTop ℕ)) =
        stoppedProcess M R N := fun R => by
      funext ω
      show M (min (R ω) (N : WithTop ℕ)).untopA ω = M (min (WithTop.some N) (R ω)).untopA ω
      rw [min_comm]; rfl
    have he := setIntegral_condExp hSN.measurableSpace_le hTi hAN
    rw [setIntegral_congr_ae (hSN.measurableSpace_le _ hAN) (hc.mono fun ω h _ => h)] at he
    rw [← hval T, ← hval S]
    exact he.symm
  · filter_upwards [hSf] with ω hω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun N hN => ?_
    have : S ω ≤ N := by rw [← hk]; exact WithTop.coe_le_coe.mpr hN
    by_cases hA' : ω ∈ A <;> simp [hA', this]
  · obtain ⟨_, _, hc⟩ := randomStopping_full_source_theorem μ ℱ M hM S T hS hT hST
      (Or.inr (Or.inl ⟨hSf, hSui⟩)) (Or.inr (Or.inl ⟨hTf, hTui⟩))
    have hTi := (source_stopping_uniformIntegrable_limit μ M T hTf hTui).1
    rw [← setIntegral_condExp hS.measurableSpace_le hTi hA]
    exact setIntegral_congr_ae (hS.measurableSpace_le _ hA) (hc.mono fun ω h _ => h)

/-- Lines 1337–1340: for an integrable time and bounded conditional
oscillations, all `M_{T∧N}` are dominated by one integrable variable (the one
built in the proof of the Doob stopping theorem); the same applies to `S`. -/
theorem source_random_time_oscillation_domination (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) (C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ n, μ[(fun ω => |M (n + 1) ω - M n ω|) | ℱ n] ≤ᵐ[μ] fun _ => C)
    (hmean : (∫⁻ ω, sourceStoppingTimeValue T ω ∂μ) < ⊤) :
    ∃ D : Ω → ℝ, Integrable D μ ∧ ∀ N, ∀ᵐ ω ∂μ, ‖stoppedProcess M T N ω‖ ≤ D ω :=
  ⟨_, sourceStoppingVariation_integrable_dominator μ ℱ M hM.integrable
    (fun n => ((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable) T hT C hC hosc hmean⟩

end ProSto.Martingales
