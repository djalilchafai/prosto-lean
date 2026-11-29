import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Data.EReal.Basic

/-! The vocabulary of discrete processes, ch-martingales.tex lines 49–65, and the
mnemonic of lines 107–112.  Each source adjective is a definition on an arbitrary
probability space; each companion theorem states the "c'est-à-dire" reformulation
written in the source, or the relation with the corresponding Mathlib notion. -/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- Source line 55–56: `X_n` is `𝓕_{n-1}`-measurable for every `n ≥ 1`, and `X_0 = 0`. -/
def SourcePredictable {E : Type*} [Zero E] [TopologicalSpace E] (𝓕 : Filtration ℕ m)
    (X : ℕ → Ω → E) : Prop :=
  (∀ n, 1 ≤ n → StronglyMeasurable[𝓕 (n - 1)] (X n)) ∧ X 0 = 0

/-- Source predictability is Mathlib's predictability (for the predictable σ-algebra of the
filtration) together with the normalization `X_0 = 0`. -/
theorem source_predictable_iff {E : Type*} [Zero E] [TopologicalSpace E]
    (𝓕 : Filtration ℕ m) (X : ℕ → Ω → E) :
    SourcePredictable 𝓕 X ↔
      (∀ n, StronglyMeasurable[𝓕 n] (X (n + 1))) ∧ X 0 = 0 ∧
      IsStronglyPredictable 𝓕 X := by
  constructor
  · rintro ⟨h, h0⟩
    have h1 : ∀ n, StronglyMeasurable[𝓕 n] (X (n + 1)) := fun n => by
      simpa using h (n + 1) (by omega)
    refine ⟨h1, h0, IsStronglyPredictable.iff_measurable_add_one.mpr ⟨?_, h1⟩⟩
    rw [h0]; exact stronglyMeasurable_const
  · rintro ⟨h1, h0, -⟩
    refine ⟨fun n hn => ?_, h0⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simpa using h1 k

/-- Source line 57–58: `𝔼|X_n| < ∞` for every `n`. -/
def SourceIntegrableProcess (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ n, ∫⁻ ω, ‖X n ω‖ₑ ∂P < ∞

/-- "c'est-à-dire `X_n ∈ L¹`": for measurable coordinates the finite first absolute moment is
membership in `L¹`, i.e. Mathlib integrability. -/
theorem source_integrable_process_iff (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, AEStronglyMeasurable (X n) P) :
    SourceIntegrableProcess P X ↔ (∀ n, MemLp (X n) 1 P) ∧ ∀ n, Integrable (X n) P := by
  have h : ∀ n, (∫⁻ ω, ‖X n ω‖ₑ ∂P < ∞) ↔ Integrable (X n) P := fun n =>
    ⟨fun h => ⟨hX n, h⟩, fun h => h.2⟩
  simp only [SourceIntegrableProcess, h, memLp_one_iff_integrable, and_self]

/-- Source line 59–60: `𝔼(X_n²) < ∞` for every `n`. -/
def SourceSquareIntegrableProcess (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P < ∞

/-- "c'est-à-dire `X_n ∈ L²`". -/
theorem source_square_integrable_process_iff (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, AEStronglyMeasurable (X n) P) :
    SourceSquareIntegrableProcess P X ↔ ∀ n, MemLp (X n) 2 P := by
  refine forall_congr' fun n => ?_
  rw [memLp_two_iff_integrable_sq (hX n)]
  constructor
  · intro h
    exact ⟨(hX n).pow 2, by
      simpa [HasFiniteIntegral, Real.enorm_eq_ofReal (sq_nonneg _)] using h⟩
  · intro h
    simpa [HasFiniteIntegral, Real.enorm_eq_ofReal (sq_nonneg _)] using h.2

/-- Source line 61: `sup_n 𝔼(|X_n|^p) < +∞`. -/
def SourceBoundedInLp (P : Measure Ω) (p : ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  (⨆ n, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) < ∞

/-- For `0 < p`, boundedness in `Lᵖ` is a uniform bound of the `Lᵖ` seminorms. -/
theorem source_bounded_in_Lp_iff (P : Measure Ω) (p : ℝ) (hp : 0 < p) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, AEStronglyMeasurable (X n) P) :
    SourceBoundedInLp P p X ↔ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, eLpNorm (X n) (ENNReal.ofReal p) P ≤ C := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have he : ∀ n, eLpNorm (X n) (ENNReal.ofReal p) P =
      (∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) ^ (1 / p) := fun n => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hX n), ENNReal.toReal_ofReal hp.le]
  simp only [SourceBoundedInLp, he]
  constructor
  · intro h
    refine ⟨(⨆ n, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) ^ (1 / p),
      ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne, fun n => ?_⟩
    exact ENNReal.rpow_le_rpow (le_iSup (fun n => ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) n) (by positivity)
  · rintro ⟨C, hC, h⟩
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.rpow_lt_top_of_nonneg hp.le hC.ne)
    have := ENNReal.rpow_le_rpow (h n) hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at this

/-- Source line 62–63: some real `C > 0` with `|X_n| ≤ C` a.s. for every `n`. -/
def SourceBoundedProcess (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ C

/-- The positivity of the constant is harmless, and the countably many a.s. bounds hold
simultaneously. -/
theorem source_bounded_process_iff (P : Measure Ω) (X : ℕ → Ω → ℝ) :
    SourceBoundedProcess P X ↔ (∃ C : ℝ, ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ C) ∧
      ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ n, |X n ω| ≤ C := by
  constructor
  · rintro ⟨C, -, h⟩
    exact ⟨⟨C, h⟩, C, ae_all_iff.mpr h⟩
  · rintro ⟨⟨C, h⟩, -⟩
    refine ⟨max C 1, by positivity, fun n => (h n).mono fun ω hω => hω.trans (le_max_left _ _)⟩

/-- Source line 64: `|X_n| < +∞` a.s. for every `n`; this notion concerns processes with
values in the extended reals. -/
def SourceFiniteProcess (P : Measure Ω) (X : ℕ → Ω → EReal) : Prop :=
  ∀ n, ∀ᵐ ω ∂P, X n ω ≠ ⊤ ∧ X n ω ≠ ⊥

/-- A finite extended-real process is a.s. equal, coordinatewise, to a real process; for a
real-valued process the condition is automatic. -/
theorem source_finite_process_iff (P : Measure Ω) (X : ℕ → Ω → EReal) :
    SourceFiniteProcess P X ↔ ∃ Y : ℕ → Ω → ℝ, ∀ n, X n =ᵐ[P] fun ω => (Y n ω : EReal) := by
  constructor
  · intro h
    refine ⟨fun n ω => (X n ω).toReal, fun n => (h n).mono fun ω hω => ?_⟩
    exact (EReal.coe_toReal hω.1 hω.2).symm
  · rintro ⟨Y, hY⟩ n
    filter_upwards [hY n] with ω hω
    rw [hω]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

theorem source_real_process_finite (P : Measure Ω) (Y : ℕ → Ω → ℝ) :
    SourceFiniteProcess P (fun n ω => (Y n ω : EReal)) :=
  (source_finite_process_iff P _).mpr ⟨Y, fun _ => ae_eq_refl _⟩

/-- Source line 65: `X_n ≥ 0` a.s. for every `n`. -/
def SourcePositiveProcess (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω

theorem source_positive_process_iff (P : Measure Ω) (X : ℕ → Ω → ℝ) :
    SourcePositiveProcess P X ↔ ∀ᵐ ω ∂P, ∀ n, 0 ≤ X n ω :=
  ae_all_iff.symm

/-- Line 49 introduces this list of adjectives: the bundled vocabulary. -/
theorem source_process_vocabulary (P : Measure Ω) (𝓕 : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, AEStronglyMeasurable (X n) P) (p : ℝ) (hp : 0 < p) :
    (SourcePredictable 𝓕 X ↔ (∀ n, StronglyMeasurable[𝓕 n] (X (n + 1))) ∧ X 0 = 0 ∧
      IsStronglyPredictable 𝓕 X) ∧
    (SourceIntegrableProcess P X ↔ (∀ n, MemLp (X n) 1 P) ∧ ∀ n, Integrable (X n) P) ∧
    (SourceSquareIntegrableProcess P X ↔ ∀ n, MemLp (X n) 2 P) ∧
    (SourceBoundedInLp P p X ↔
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, eLpNorm (X n) (ENNReal.ofReal p) P ≤ C) ∧
    (SourceBoundedProcess P X ↔ (∃ C : ℝ, ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ C) ∧
      ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ n, |X n ω| ≤ C) ∧
    SourceFiniteProcess P (fun n ω => (X n ω : EReal)) ∧
    (SourcePositiveProcess P X ↔ ∀ᵐ ω ∂P, ∀ n, 0 ≤ X n ω) :=
  ⟨source_predictable_iff 𝓕 X, source_integrable_process_iff P X hX,
    source_square_integrable_process_iff P X hX, source_bounded_in_Lp_iff P p hp X hX,
    source_bounded_process_iff P X, source_real_process_finite P X,
    source_positive_process_iff P X⟩

/-- Mnemonic of lines 107–112: a monotone convergent sequence that increases ("croître") lies
under ("sous") its limit, one that decreases lies over ("sur") it; correspondingly expectations
increase along submartingales and decrease along supermartingales. -/
theorem source_sub_super_mnemonic (u v : ℕ → ℝ) (a b : ℝ)
    (hu : Monotone u) (hua : Tendsto u atTop (𝓝 a))
    (hv : Antitone v) (hvb : Tendsto v atTop (𝓝 b))
    (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℕ m) (X Y : ℕ → Ω → ℝ)
    (hX : Submartingale X 𝓕 P) (hY : Supermartingale Y 𝓕 P) :
    (∀ n, u n ≤ a) ∧ (∀ n, b ≤ v n) ∧
      Monotone (fun n => ∫ ω, X n ω ∂P) ∧ Antitone (fun n => ∫ ω, Y n ω ∂P) :=
  ⟨fun n => hu.ge_of_tendsto hua n, fun n => hv.le_of_tendsto hvb n,
    fun _ _ hij => hX.setIntegral_le hij MeasurableSet.univ |>.trans_eq' (by simp) |>.trans_eq
      (by simp),
    fun _ _ hij => (hY.setIntegral_le hij MeasurableSet.univ).trans_eq' (by simp) |>.trans_eq
      (by simp)⟩

end ProSto.Martingales
