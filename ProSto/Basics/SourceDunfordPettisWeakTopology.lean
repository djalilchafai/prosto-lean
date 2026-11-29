import Mathlib
import ProSto.Basics.SourceUniformIntegrabilityCriteria

/-!
# The weak topology `σ(L¹, L^∞)` (ch-rappels.tex, remark lines 974–987)

`WeakL1 P` is a type synonym of `L¹(Ω, 𝓕, P)` (real valued) carrying the
coarsest topology making every map `X ↦ E(X h) = ∫ X h dP` continuous, where
`h` ranges over **all** essentially bounded measurable real functions
(`MemLp h ∞ P`).  It is defined literally as the topology induced by
`X ↦ (h ↦ ∫ X h dP)` into the product space `ℝ^{L^∞}`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Basics.DunfordPettis

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Essentially bounded measurable real test functions `h ∈ L^∞`. -/
abbrev LinftyTest := {h : Ω → ℝ // MemLp h ∞ P}

/-- The duality pairing `⟨X, h⟩ = E(X h) = ∫ X h dP` between `L¹` and `L^∞`. -/
def pairing (X : Lp ℝ 1 P) (h : LinftyTest P) : ℝ := ∫ ω, X ω * h.1 ω ∂P

/-- `L¹(Ω, 𝓕, P)` with the weak topology `σ(L¹, L^∞)` (type synonym). -/
def WeakL1 : Type _ := Lp ℝ 1 P

/-- The topology `σ(L¹, L^∞)`: induced by `X ↦ (h ↦ ∫ X h dP) ∈ ℝ^{L^∞}`. -/
instance weakL1Topology : TopologicalSpace (WeakL1 P) :=
  TopologicalSpace.induced (fun X (h : LinftyTest P) => pairing P X h) Pi.topologicalSpace

/-- The identity `L¹ → WeakL1`. -/
def toWeak : Lp ℝ 1 P → WeakL1 P := id

/-- The identity `WeakL1 → L¹`. -/
def ofWeak : WeakL1 P → Lp ℝ 1 P := id

@[simp] theorem ofWeak_toWeak (X : Lp ℝ 1 P) : ofWeak P (toWeak P X) = X := rfl
@[simp] theorem toWeak_ofWeak (X : WeakL1 P) : toWeak P (ofWeak P X) = X := rfl

/-- The embedding of `WeakL1` into the product space `ℝ^{L^∞}`. -/
def embed (X : WeakL1 P) : LinftyTest P → ℝ := fun h => pairing P (ofWeak P X) h

theorem isInducing_embed : IsInducing (embed P) := ⟨rfl⟩

theorem continuous_pairing (h : LinftyTest P) :
    Continuous (fun X : WeakL1 P => pairing P (ofWeak P X) h) :=
  (continuous_apply h).comp (isInducing_embed P).continuous

/-- Convergence in `σ(L¹,L^∞)` is convergence of every `E(X h)`, `h ∈ L^∞`. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} (f : ι → WeakL1 P) (Y : WeakL1 P) :
    Tendsto f l (𝓝 Y) ↔
      ∀ h : LinftyTest P, Tendsto (fun i => pairing P (ofWeak P (f i)) h) l
        (𝓝 (pairing P (ofWeak P Y) h)) := by
  rw [(isInducing_embed P).tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- Relative compactness for `σ(L¹,L^∞)`: the weak closure is compact. -/
def RelCompact {I : Type*} (X : I → Lp ℝ 1 P) : Prop :=
  IsCompact (closure (Set.range fun i => toWeak P (X i)))

/-- Relative sequential compactness for `σ(L¹,L^∞)`: every sequence of members
of the family has a subsequence converging (in `L¹`, weakly) to some limit. -/
def RelSeqCompact {I : Type*} (X : I → Lp ℝ 1 P) : Prop :=
  ∀ u : ℕ → I, ∃ (Y : WeakL1 P) (φ : ℕ → ℕ), StrictMono φ ∧
    Tendsto (fun n => toWeak P (X (u (φ n)))) atTop (𝓝 Y)

/-! ### Basic estimates -/

variable {P}

theorem LinftyTest.exists_bound (h : LinftyTest P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, |h.1 ω| ≤ C := by
  refine ⟨(eLpNorm h.1 ∞ P).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNorm h.1 ∞ P ≠ ∞ := h.2.eLpNorm_ne_top
  rw [eLpNorm_exponent_top h.2.aestronglyMeasurable] at hfin ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := h.1) (μ := P)] with ω hω
  rw [Real.enorm_eq_ofReal_abs] at hω
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hω

theorem integrable_mul_test (X : Ω → ℝ) (hX : Integrable X P) (h : LinftyTest P) :
    Integrable (fun ω => X ω * h.1 ω) P :=
  hX.mul_of_top_left h.2

theorem integrable_pairing (X : Lp ℝ 1 P) (h : LinftyTest P) :
    Integrable (fun ω => X ω * h.1 ω) P :=
  integrable_mul_test _ (L1.integrable_coeFn X) h

theorem abs_integral_mul_le (X : Ω → ℝ) (hX : Integrable X P) (g : Ω → ℝ) (C : ℝ)
    (hg : ∀ᵐ ω ∂P, |g ω| ≤ C) :
    |∫ ω, X ω * g ω ∂P| ≤ C * ∫ ω, |X ω| ∂P := by
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hX.abs.const_mul C) ?_)
  filter_upwards [hg] with ω hω
  rw [abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

/-- The test function given by a bounded measurable function. -/
def boundedTest (g : Ω → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ ω, |g ω| ≤ C) :
    LinftyTest P :=
  ⟨g, memLp_top_of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)⟩

/-- The indicator test function `1_A`. -/
def indTest (A : Set Ω) (hA : MeasurableSet A) : LinftyTest P :=
  boundedTest (A.indicator fun _ => (1:ℝ)) (measurable_const.indicator hA) 1
    (fun ω => by by_cases h : ω ∈ A <;> simp [h])

theorem pairing_indTest (X : Lp ℝ 1 P) (A : Set Ω) (hA : MeasurableSet A) :
    pairing P X (indTest A hA) = ∫ ω in A, X ω ∂P := by
  unfold pairing indTest boundedTest
  rw [← integral_indicator hA]
  congr 1; funext ω
  by_cases h : ω ∈ A <;> simp [h]

theorem pairing_neg (X : Lp ℝ 1 P) (h : LinftyTest P) :
    pairing P (-X) h = - pairing P X h := by
  unfold pairing
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg X] with ω hω
  rw [hω]; simp

/-- Absolute continuity of the integral of a single integrable function. -/
theorem exists_absCont (g : Ω → ℝ) (hg : Integrable g P) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ A : Set Ω, MeasurableSet A → P A ≤ ENNReal.ofReal d →
      ∫ ω in A, |g ω| ∂P ≤ η := by
  have hfin : ∫⁻ ω, ENNReal.ofReal |g ω| ∂P ≠ ∞ := by
    have := (ofReal_integral_norm_eq_lintegral_enorm hg).symm
    simp only [Real.enorm_eq_ofReal_abs] at this
    rw [this]; exact ENNReal.ofReal_ne_top
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ0
  refine ⟨r, ENNReal.ofReal_pos.1 hr0, fun A hA hPA => ?_⟩
  have h1 := hδ A (hPA.trans_lt hrδ)
  have h2 := (ofReal_integral_norm_eq_lintegral_enorm (hg.restrict (s := A))).symm
  simp only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs] at h2
  rw [h2] at h1
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (integral_nonneg fun _ => abs_nonneg _)).1 h1).le

theorem abs_setIntegral_le_of_subset (g : Ω → ℝ) (hg : Integrable g P) {W V : Set Ω}
    (hWV : W ⊆ V) :
    |∫ ω in W, g ω ∂P| ≤ ∫ ω in V, |g ω| ∂P :=
  (abs_integral_le_integral_abs).trans (setIntegral_mono_set hg.abs.integrableOn
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hWV))

/-! ### Bridge with the course's criterion (ii) of uniform integrability -/

theorem sourceAbsEvent_eq (f : Ω → ℝ) (hf : Integrable f P) {A : Set Ω} (hA : MeasurableSet A) :
    sourceAbsEvent P f A = ENNReal.ofReal (∫ ω in A, |f ω| ∂P) := by
  unfold sourceAbsEvent
  rw [lintegral_indicator hA]
  have := ofReal_integral_norm_eq_lintegral_enorm (hf.restrict (s := A))
  simp only [Real.norm_eq_abs] at this
  exact this.symm

theorem lintegral_enorm_eq (f : Ω → ℝ) (hf : Integrable f P) :
    ∫⁻ ω, ‖f ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, |f ω| ∂P) := by
  have := ofReal_integral_norm_eq_lintegral_enorm hf
  simp only [Real.norm_eq_abs] at this
  exact this.symm

/-- Criterion (ii) of theorem `ui` for a family of `L¹`, in real terms. -/
theorem uiEpsDelta_iff {I : Type*} (X : I → Lp ℝ 1 P) :
    SourceUIEpsDelta P (fun i => ⇑(X i)) ↔
      (∃ C : ℝ, ∀ i, ∫ ω, |X i ω| ∂P ≤ C) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Ω, MeasurableSet A →
        P A ≤ ENNReal.ofReal δ → ∀ i, ∫ ω in A, |X i ω| ∂P ≤ ε) := by
  have hint : ∀ i, Integrable (⇑(X i)) P := fun i => L1.integrable_coeFn _
  unfold SourceUIEpsDelta
  simp only [lintegral_enorm_eq _ (hint _)]
  refine and_congr ⟨fun h => ⟨(⨆ i, ENNReal.ofReal (∫ ω, |X i ω| ∂P)).toReal, fun i => ?_⟩,
    fun ⟨C, hC⟩ => ?_⟩ (forall₂_congr fun ε hε => exists_congr fun δ => and_congr_right
      fun _ => forall₂_congr fun A hA => imp_congr_right fun _ => ?_)
  · rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]
    exact ENNReal.toReal_mono h.ne
      (le_iSup (fun i => ENNReal.ofReal (∫ ω, |X i ω| ∂P)) i)
  · exact lt_of_le_of_lt (iSup_le fun i => ENNReal.ofReal_le_ofReal (hC i))
      ENNReal.ofReal_lt_top
  · simp only [sourceAbsEvent_eq _ (hint _) hA, iSup_le_iff]
    exact forall_congr' fun i => ENNReal.ofReal_le_ofReal_iff hε.le

end ProSto.Basics.DunfordPettis
