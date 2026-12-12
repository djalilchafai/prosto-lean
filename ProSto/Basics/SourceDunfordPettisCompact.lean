import ProSto.Basics.SourceDunfordPettisWeakTopology

/-!
# Dunford–Pettis, sufficiency: u.i. ⇒ weak relative compactness

ch-rappels.tex, remark lines 974–987, implication (i) ⇒ (ii).

`σ(L¹,L^∞)` is the topology induced by the embedding `X ↦ (h ↦ E(X h))` of
`L¹` into the product space `ℝ^{L^∞}`.  For a u.i. family the image lies in a
product of compact intervals (Tychonoff), so its closure `K̃` in the product is
compact.  Every `φ ∈ K̃` is linear, bounded, compatible with a.e. equality, and
inherits the uniform absolute continuity: `|φ(1_A)| ≤ ε` when `P(A) ≤ δ_ε`.
Hence `A ↦ φ(1_A)` is a signed measure absolutely continuous with respect to
`P`; the Radon–Nikodym theorem gives `Y ∈ L¹` with `φ(1_A) = E(Y 1_A)`, and
uniform approximation of bounded measurable functions by step functions gives
`φ(h) = E(Y h)` for all `h ∈ L^∞`.  So `K̃` lies in the image of `L¹`, which
proves that the weak closure of the family is compact.
-/

open MeasureTheory Filter Set Topology Function
open scoped ENNReal
noncomputable section
namespace ProSto.Basics.DunfordPettis

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Arithmetic of test functions -/

/-- Sum of two test functions. -/
def tadd (h₁ h₂ : LinftyTest P) : LinftyTest P := ⟨fun ω => h₁.1 ω + h₂.1 ω, h₁.2.add h₂.2⟩

/-- Scalar multiple of a test function. -/
def tsmul (c : ℝ) (h : LinftyTest P) : LinftyTest P := ⟨fun ω => c * h.1 ω, h.2.const_mul c⟩

/-- "Good" functionals on `L^∞`: linear, compatible with a.e. equality and
bounded by `C ‖h‖_∞`. -/
structure GoodFun (L : LinftyTest P → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  add : ∀ h₁ h₂, L (tadd h₁ h₂) = L h₁ + L h₂
  smul : ∀ c h, L (tsmul c h) = c * L h
  congr : ∀ h₁ h₂ : LinftyTest P, h₁.1 =ᵐ[P] h₂.1 → L h₁ = L h₂
  bound : ∀ (h : LinftyTest P) (M : ℝ), 0 ≤ M → (∀ᵐ ω ∂P, |h.1 ω| ≤ M) → |L h| ≤ C * M

/-- The pairing with an element of `L¹` is a good functional. -/
theorem goodFun_pairing (Y : Lp ℝ 1 P) : GoodFun (pairing P Y) (∫ ω, |Y ω| ∂P) where
  nonneg := integral_nonneg fun _ => abs_nonneg _
  add h₁ h₂ := by
    unfold pairing tadd
    rw [← integral_add (integrable_pairing Y h₁) (integrable_pairing Y h₂)]
    congr 1; funext ω; ring
  smul c h := by
    unfold pairing tsmul
    rw [← integral_const_mul]
    congr 1; funext ω; ring
  congr h₁ h₂ hh := by
    unfold pairing
    refine integral_congr_ae ?_
    filter_upwards [hh] with ω hω
    rw [hω]
  bound h M _ hM := by
    rw [mul_comm]; exact abs_integral_mul_le _ (L1.integrable_coeFn Y) _ M hM

namespace GoodFun

variable {L : LinftyTest P → ℝ} {C : ℝ}

theorem eq_zero_of_ae (hL : GoodFun L C) (h : LinftyTest P) (hh : h.1 =ᵐ[P] 0) : L h = 0 := by
  have : L h = L (tsmul 0 h) := hL.congr _ _ (by
    filter_upwards [hh] with ω hω
    simp [tsmul, hω])
  rw [this, hL.smul, zero_mul]

theorem sum_ind (hL : GoodFun L C) (c : ℤ → ℝ) (A : ℤ → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (s : Finset ℤ) : ∀ (f : Ω → ℝ) (hf : MemLp f ∞ P),
      (∀ ω, f ω = ∑ k ∈ s, c k * (A k).indicator (fun _ => (1:ℝ)) ω) →
      L ⟨f, hf⟩ = ∑ k ∈ s, c k * L (indTest (A k) (hA k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hfeq
    simp only [Finset.sum_empty] at hfeq ⊢
    exact hL.eq_zero_of_ae _ (Eventually.of_forall fun ω => by simp [hfeq ω])
  | insert a s has ih =>
    intro f hf hfeq
    set f' : Ω → ℝ := fun ω => ∑ k ∈ s, c k * (A k).indicator (fun _ => (1:ℝ)) ω with hf'
    have hf'm : Measurable f' := Finset.measurable_sum s fun k _ =>
      (measurable_const.indicator (hA k)).const_mul (c k)
    have hf'b : ∀ ω, |f' ω| ≤ ∑ k ∈ s, |c k| := fun ω =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        by_cases h : ω ∈ A k <;> simp [h])
    set t' : LinftyTest P := boundedTest f' hf'm _ hf'b
    have h1 : L ⟨f, hf⟩ = L (tadd (tsmul (c a) (indTest (A a) (hA a))) t') :=
      hL.congr _ _ (Eventually.of_forall fun ω => by
        simp only [hfeq ω, Finset.sum_insert has, tadd, tsmul, indTest, boundedTest, t', hf'])
    rw [h1, hL.add, hL.smul, Finset.sum_insert has]
    congr 1
    exact ih f' t'.2 (fun ω => rfl)

/-- Bounded measurable representative of a test function. -/
theorem exists_bounded_rep (h : LinftyTest P) :
    ∃ (g : Ω → ℝ) (M : ℝ), Measurable g ∧ 0 ≤ M ∧ (∀ ω, |g ω| ≤ M) ∧ h.1 =ᵐ[P] g := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hae := h.2.aestronglyMeasurable.aemeasurable
  refine ⟨fun ω => max (-M) (min M (hae.mk _ ω)), M,
    measurable_const.max (measurable_const.min hae.measurable_mk), hM0, fun ω => ?_, ?_⟩
  · rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  · filter_upwards [hae.ae_eq_mk, hM] with ω hω hb
    rw [← hω]
    rw [abs_le] at hb
    rw [min_eq_right hb.2, max_eq_right hb.1]

/-- Two good functionals agreeing on indicators agree everywhere. -/
theorem eq_of_ind {L₁ L₂ : LinftyTest P → ℝ} {C₁ C₂ : ℝ} (h₁ : GoodFun L₁ C₁)
    (h₂ : GoodFun L₂ C₂) (hind : ∀ A (hA : MeasurableSet A), L₁ (indTest A hA) = L₂ (indTest A hA))
    (h : LinftyTest P) : L₁ h = L₂ h := by
  obtain ⟨g, M, hgm, hM0, hgM, hhg⟩ := exists_bounded_rep h
  set tg : LinftyTest P := boundedTest g hgm M hgM
  have e₁ : L₁ h = L₁ tg := h₁.congr _ _ hhg
  have e₂ : L₂ h = L₂ tg := h₂.congr _ _ hhg
  rw [e₁, e₂]
  -- step approximation at scale `1/N`
  have key : ∀ n : ℕ, |L₁ tg - L₂ tg| ≤ (C₁ + C₂) * (1 / ((n:ℝ) + 1)) := by
    intro n
    set N : ℝ := (n:ℝ) + 1 with hN
    have hNpos : 0 < N := by positivity
    set fl : Ω → ℤ := fun ω => ⌊N * g ω⌋ with hfl
    have hflm : Measurable fl := Int.measurable_floor.comp (measurable_const.mul hgm)
    set K : ℤ := ⌈N * M⌉ with hK
    set A : ℤ → Set Ω := fun k => fl ⁻¹' {k} with hA
    have hAm : ∀ k, MeasurableSet (A k) := fun k => hflm (measurableSet_singleton k)
    set gn : Ω → ℝ := fun ω => (fl ω : ℝ) / N with hgn
    have hmem : ∀ ω, fl ω ∈ Finset.Icc (-K) K := by
      intro ω
      have hb := abs_le.1 (hgM ω)
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast
        have : -(N * M) ≤ N * g ω := by nlinarith
        linarith [Int.le_ceil (N * M)]
      · rw [Int.floor_le_iff]
        have : N * g ω ≤ N * M := by nlinarith
        linarith [Int.le_ceil (N * M)]
    have hgn_eq : ∀ ω, gn ω = ∑ k ∈ Finset.Icc (-K) K,
        ((k:ℝ) / N) * (A k).indicator (fun _ => (1:ℝ)) ω := by
      intro ω
      rw [Finset.sum_eq_single (fl ω)]
      · simp [hgn, hA]
      · intro k _ hk
        simp [hA, Set.indicator, Ne.symm hk]
      · intro h; exact absurd (hmem ω) h
    have hgnm : Measurable gn := (measurable_from_top.comp hflm).div_const N
    have hgnb : ∀ ω, |gn ω| ≤ ∑ k ∈ Finset.Icc (-K) K, |(k:ℝ) / N| := fun ω => by
      rw [hgn_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      by_cases h : ω ∈ A k <;> simp [h]
    set tn : LinftyTest P := boundedTest gn hgnm _ hgnb
    have hdiff : ∀ ω, |g ω - gn ω| ≤ 1 / N := by
      intro ω
      have h1 := Int.floor_le (N * g ω)
      have h2 := Int.lt_floor_add_one (N * g ω)
      simp only [hgn]
      rw [show g ω - (fl ω : ℝ) / N = (N * g ω - fl ω) / N by field_simp,
        abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos, abs_le]
      constructor <;> linarith
    have hrm : Measurable fun ω => g ω - gn ω := hgm.sub hgnm
    set tr : LinftyTest P := boundedTest (fun ω => g ω - gn ω) hrm _ hdiff
    have hsplit : ∀ {L : LinftyTest P → ℝ} {C : ℝ}, GoodFun L C → L tg = L tn + L tr := by
      intro L C hL
      rw [← hL.add]
      exact hL.congr _ _ (Eventually.of_forall fun ω => by
        simp [tg, tn, tr, tadd, boundedTest])
    have hstep : L₁ tn = L₂ tn := by
      rw [show tn = ⟨gn, tn.2⟩ from rfl,
        h₁.sum_ind (fun k => (k:ℝ) / N) A hAm _ gn tn.2 hgn_eq,
        h₂.sum_ind (fun k => (k:ℝ) / N) A hAm _ gn tn.2 hgn_eq]
      exact Finset.sum_congr rfl fun k _ => by rw [hind]
    have hb₁ := h₁.bound tr (1 / N) (by positivity) (Eventually.of_forall hdiff)
    have hb₂ := h₂.bound tr (1 / N) (by positivity) (Eventually.of_forall hdiff)
    rw [hsplit h₁, hsplit h₂, hstep, add_sub_add_left_eq_sub, add_mul]
    exact (abs_sub _ _).trans (add_le_add hb₁ hb₂)
  by_contra hne
  have hpos : 0 < |L₁ tg - L₂ tg| := abs_pos.2 (sub_ne_zero.2 hne)
  have hC : 0 ≤ C₁ + C₂ := add_nonneg h₁.nonneg h₂.nonneg
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < |L₁ tg - L₂ tg| / (C₁ + C₂ + 1) by positivity)
  have := key n
  have h3 : (C₁ + C₂) * (1 / ((n:ℝ) + 1)) < |L₁ tg - L₂ tg| := by
    calc (C₁ + C₂) * (1 / ((n:ℝ) + 1)) ≤ (C₁ + C₂ + 1) * (1 / ((n:ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (C₁ + C₂ + 1) * (|L₁ tg - L₂ tg| / (C₁ + C₂ + 1)) := by gcongr
      _ = |L₁ tg - L₂ tg| := by field_simp
  linarith

end GoodFun

/-! ### Points of the closure of the image in `ℝ^{L^∞}` -/

section Closure

variable [IsProbabilityMeasure P]

theorem indTest_union (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    (indTest (A ∪ B) (hA.union hB) : LinftyTest P).1 =
      (tadd (indTest A hA) (indTest B hB) : LinftyTest P).1 := by
  funext ω
  simp only [indTest, boundedTest, tadd]
  by_cases hωA : ω ∈ A
  · have hωB : ω ∉ B := Set.disjoint_left.1 hAB hωA
    simp [hωA, hωB]
  · by_cases hωB : ω ∈ B <;> simp [hωA, hωB]

/-- A functional `φ` on `L^∞` satisfying the properties inherited by the
closure of a u.i. family. -/
structure ClusterFun (φ : LinftyTest P → ℝ) (C : ℝ) : Prop where
  good : GoodFun φ C
  ui : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A (hA : MeasurableSet A),
    P A ≤ ENNReal.ofReal δ → |φ (indTest A hA)| ≤ ε

/-- The set function `A ↦ φ(1_A)`. -/
def setFun (φ : LinftyTest P → ℝ) (A : Set Ω) : ℝ :=
  by classical exact if hA : MeasurableSet A then φ (indTest A hA) else 0

namespace ClusterFun

variable {φ : LinftyTest P → ℝ} {C : ℝ}

theorem setFun_of_meas (φ : LinftyTest P → ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    setFun φ A = φ (indTest A hA) := by
  unfold setFun; rw [dite_eq_left hA]

theorem setFun_union (hφ : ClusterFun φ C) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    setFun φ (A ∪ B) = setFun φ A + setFun φ B := by
  rw [setFun_of_meas φ hA, setFun_of_meas φ hB, setFun_of_meas φ (hA.union hB),
    ← hφ.good.add]
  exact hφ.good.congr _ _ (Eventually.of_forall fun ω => by rw [indTest_union A B hA hB hAB])

theorem setFun_null (hφ : ClusterFun φ C) {A : Set Ω} (hPA : P A = 0) : setFun φ A = 0 := by
  by_cases hA : MeasurableSet A
  · rw [setFun_of_meas φ hA]
    refine hφ.good.eq_zero_of_ae _ ?_
    have : ∀ᵐ ω ∂P, ω ∉ A := measure_eq_zero_iff_ae_notMem.1 hPA
    filter_upwards [this] with ω hω
    simp [indTest, boundedTest, hω]
  · unfold setFun; rw [dite_eq_right hA]

theorem setFun_finset (hφ : ClusterFun φ C) (f : ℕ → Set Ω) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    setFun φ (⋃ i ∈ s, f i) = ∑ i ∈ s, setFun φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    exact hφ.setFun_null measure_empty
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has,
      hφ.setFun_union (hf a) (Finset.measurableSet_biUnion s fun i _ => hf i), ih]
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (show a ≠ i by rintro rfl; exact has hi)

/-- The signed measure `A ↦ φ(1_A)`. -/
def toSignedMeasure (hφ : ClusterFun φ C) : SignedMeasure Ω where
  measureOf' := setFun φ
  empty' := hφ.setFun_null measure_empty
  not_measurable' A hA := by unfold setFun; rw [dite_eq_right hA]
  m_iUnion' f hf hd := by
    classical
    set U := ⋃ i, f i with hU
    have hUm : MeasurableSet U := MeasurableSet.iUnion hf
    set T : ℕ → Set Ω := fun N => U \ ⋃ i ∈ Finset.range N, f i with hT
    have hTm : ∀ N, MeasurableSet (T N) := fun N =>
      hUm.diff (Finset.measurableSet_biUnion _ fun i _ => hf i)
    have hTanti : Antitone T := fun N N' hNN' ω hω =>
      ⟨hω.1, fun h => hω.2 (by
        obtain ⟨i, hi, hωi⟩ := Set.mem_iUnion₂.1 h
        exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi)
          hNN'), hωi⟩)⟩
    have hTinter : (⋂ N, T N) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      rw [Set.mem_iInter] at hω
      obtain ⟨i, hωi⟩ := Set.mem_iUnion.1 (hω 0).1
      exact (hω (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_self i), hωi⟩)
    have hT0 : Tendsto (fun N => P (T N)) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := P) (fun N => (hTm N).nullMeasurableSet) hTanti
        ⟨0, measure_ne_top _ _⟩
      rwa [hTinter, measure_empty] at this
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hui⟩ := hφ.ui (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hT0.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
    refine ⟨Finset.range N, fun s hs => ?_⟩
    have hsm : MeasurableSet (⋃ i ∈ s, f i) := Finset.measurableSet_biUnion s fun i _ => hf i
    have hsub : (⋃ i ∈ s, f i) ⊆ U := Set.iUnion₂_subset fun i _ => Set.subset_iUnion f i
    have hdecomp : setFun φ U = setFun φ (⋃ i ∈ s, f i) + setFun φ (U \ ⋃ i ∈ s, f i) := by
      conv_lhs => rw [← Set.union_sdiff_cancel hsub]
      exact hφ.setFun_union hsm (hUm.diff hsm) Set.disjoint_sdiff_right
    have hsmall : P (U \ ⋃ i ∈ s, f i) ≤ ENNReal.ofReal δ := by
      refine (measure_mono ?_).trans (hN N le_rfl)
      refine Set.sdiff_subset_sdiff_right ?_
      exact Set.biUnion_subset_biUnion_left (fun i hi => hs (by simpa using hi))
    have := hui _ (hUm.diff hsm) hsmall
    rw [← setFun_of_meas φ (hUm.diff hsm)] at this
    rw [Real.dist_eq, ← hφ.setFun_finset f hf hd s, hdecomp]
    have : |setFun φ (⋃ i ∈ s, f i) - (setFun φ (⋃ i ∈ s, f i) + setFun φ (U \ ⋃ i ∈ s, f i))|
        = |setFun φ (U \ ⋃ i ∈ s, f i)| := by rw [sub_add_cancel_left, abs_neg]
    rw [this]
    linarith

theorem toSignedMeasure_apply (hφ : ClusterFun φ C) {A : Set Ω} (hA : MeasurableSet A) :
    hφ.toSignedMeasure A = φ (indTest A hA) := setFun_of_meas φ hA

/-- Radon–Nikodym: a cluster functional is the pairing with some `Y ∈ L¹`. -/
theorem exists_L1 (hφ : ClusterFun φ C) : ∃ Y : Lp ℝ 1 P, ∀ h, φ h = pairing P Y h := by
  have hac : hφ.toSignedMeasure ≪ᵥ P.toENNRealVectorMeasure :=
    VectorMeasure.AbsolutelyContinuous.mk fun A hA hPA => by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hPA
      exact hφ.setFun_null hPA
  have hrn := hφ.toSignedMeasure.withDensityᵥ_rnDeriv_eq P hac
  have hint := hφ.toSignedMeasure.integrable_rnDeriv P
  set Y := hint.toL1 _
  refine ⟨Y, fun h => GoodFun.eq_of_ind hφ.good (goodFun_pairing Y) (fun A hA => ?_) h⟩
  rw [← hφ.toSignedMeasure_apply hA, ← hrn, withDensityᵥ_apply hint hA, pairing_indTest]
  exact setIntegral_congr_ae hA (by
    filter_upwards [Integrable.coeFn_toL1 hint] with ω hω _
    exact hω.symm)

end ClusterFun

end Closure

/-! ### Compactness -/

/-- Sufficiency in Dunford–Pettis: a u.i. family of `L¹` (criterion (ii),
in real terms) is relatively compact for `σ(L¹,L^∞)`. -/
theorem relCompact_of_ui [IsProbabilityMeasure P] {I : Type*} (X : I → Lp ℝ 1 P)
    (hbdd : ∃ C : ℝ, ∀ i, ∫ ω, |X i ω| ∂P ≤ C)
    (hui : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Ω, MeasurableSet A →
      P A ≤ ENNReal.ofReal δ → ∀ i, ∫ ω in A, |X i ω| ∂P ≤ ε) :
    RelCompact P X := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  set C := max C₀ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCi : ∀ i, ∫ ω, |X i ω| ∂P ≤ C := fun i => (hC₀ i).trans (le_max_left _ _)
  set S : Set (WeakL1 P) := range fun i => toWeak P (X i) with hS
  set ι := embed P
  set Kt := closure (ι '' S) with hKt
  -- every point of `Kt` is a cluster functional
  have hcl : ∀ φ ∈ Kt, ClusterFun φ C := by
    intro φ hφ
    -- generic transfer of closed properties
    have tr : ∀ T : Set (LinftyTest P → ℝ), IsClosed T → (∀ i, ι (toWeak P (X i)) ∈ T) →
        φ ∈ T := fun T hT hX => closure_minimal (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hX i) hT hφ
    have ev : ∀ h : LinftyTest P, Continuous fun ψ : LinftyTest P → ℝ => ψ h :=
      fun h => continuous_apply h
    refine ⟨⟨hC0, fun h₁ h₂ => ?_, fun c h => ?_, fun h₁ h₂ hh => ?_, fun h M hM hb => ?_⟩, ?_⟩
    · exact tr {ψ | ψ (tadd h₁ h₂) = ψ h₁ + ψ h₂} (isClosed_eq (ev _) ((ev _).add (ev _)))
        fun i => (goodFun_pairing (X i)).add h₁ h₂
    · exact tr {ψ | ψ (tsmul c h) = c * ψ h} (isClosed_eq (ev _) (continuous_const.mul (ev _)))
        fun i => (goodFun_pairing (X i)).smul c h
    · exact tr {ψ | ψ h₁ = ψ h₂} (isClosed_eq (ev _) (ev _))
        fun i => (goodFun_pairing (X i)).congr h₁ h₂ hh
    · refine tr {ψ | |ψ h| ≤ C * M} (isClosed_le (ev h).abs continuous_const) fun i => ?_
      exact ((goodFun_pairing (X i)).bound h M hM hb).trans
        (mul_le_mul_of_nonneg_right (hCi i) hM)
    · intro ε hε
      obtain ⟨δ, hδ, hδX⟩ := hui ε hε
      refine ⟨δ, hδ, fun A hA hPA => ?_⟩
      refine tr {ψ | |ψ (indTest A hA)| ≤ ε} (isClosed_le (ev _).abs continuous_const)
        fun i => ?_
      show |pairing P (X i) (indTest A hA)| ≤ ε
      rw [pairing_indTest]
      exact (abs_integral_le_integral_abs).trans (hδX A hA hPA i)
  -- `Kt` lies in the image of `L¹`
  have hrange : Kt ⊆ range ι := by
    intro φ hφ
    obtain ⟨Y, hY⟩ := (hcl φ hφ).exists_L1
    exact ⟨toWeak P Y, funext fun h => (hY h).symm⟩
  -- `Kt` is compact (Tychonoff)
  have hKtc : IsCompact Kt := by
    choose M hM0 hM using fun h : LinftyTest P => h.exists_bound
    refine (isCompact_univ_pi fun h => isCompact_Icc (a := -(C * M h)) (b := C * M h)).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ (isClosed_set_pi fun h _ => isClosed_Icc))
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ h -
    have := ((goodFun_pairing (X i)).bound h (M h) (hM0 h) (hM h)).trans
      (mul_le_mul_of_nonneg_right (hCi i) (hM0 h))
    exact abs_le.1 this
  -- transfer back through the inducing map
  unfold RelCompact
  rw [(isInducing_embed P).isCompact_iff, (isInducing_embed P).closure_eq_preimage_closure_image,
    Set.image_preimage_eq_of_subset hrange]
  exact hKtc

end ProSto.Basics.DunfordPettis
