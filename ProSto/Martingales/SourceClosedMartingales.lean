import ProSto.Martingales.SourceUpcrossingConvergence
import ProSto.Martingales.StoppingUISourceTheorem
import ProSto.Martingales.ClosedMartingaleUniformIntegrability
import ProSto.Martingales.ClosedMartingaleTerminalIdentification
import ProSto.Martingales.LpBoundedSourceTheorem
import ProSto.Basics.SourceUniformIntegrabilityCriteria
import ProSto.Basics.SourceUniformIntegrabilityExamples

/-!
# Closed or uniformly integrable martingales (theorem `marfer`)

Source: `ch-martingales.tex`, theorem `marfer`, its corollary for martingales
bounded in `L^p`, and its proof, lines 2225–2333. Thin endpoints over the
accepted `ClosedMartingale*` modules (with the spurious `[MeasureSpace Ω]`
instance of some of them discharged internally by `μ`), plus new proofs of:

* the contraction step of (i)⇒(ii);
* (ii)⇒(i) via the source upcrossing route (L¹ bound, a.s. limit, L¹ limit by u.i.);
* the source's de La Vallée Poussin + conditional Jensen chain for an
  arbitrary family of conditional expectations, with the source potential
  `φ : ℝ₊ → ℝ₊` convex, increasing, `φ(x)/x → ∞`;
* the `L^p`-bounded corollary.

Commented lines 2236, 2241–2244, 2278–2316 are not formalized.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

open Classical

/-- The three conditions (i), (ii), (iii) of `marfer`. -/
def SourceMarferI {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (M : ℕ → Ω → ℝ) : Prop :=
  ∃ L : Ω → ℝ, Integrable L μ ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
    Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)

def SourceMarferII {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) : Prop :=
  ∃ X : Ω → ℝ, Integrable X μ ∧ ∀ n, μ[X | ℱ n] =ᵐ[μ] M n

/-- Source lines 2225–2234, theorem `marfer`: for a martingale,
(i) a.s. and L¹ convergence to `M_∞ ∈ L¹`, (ii) closedness, (iii) u.i. are
equivalent. -/
theorem source_marfer_equivalence
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) :
    (SourceMarferI μ M ↔ SourceMarferII μ ℱ M) ∧
    (SourceMarferII μ ℱ M ↔ UniformIntegrable M 1 μ) ∧
    (SourceMarferI μ M ↔ UniformIntegrable M 1 μ) := by
  have h := closedMartingale_source_equivalence μ ℱ M hM
  exact ⟨h.1, h.2, h.1.trans h.2⟩

/-- Source lines 2237–2239: in that case `M_∞ = E(X | ℱ_∞)` with
`ℱ_∞ = σ(⋃ ℱ_n)`, and `M_n = E(M_∞ | ℱ_n)`; `M_∞` can be chosen
`ℱ_∞`-measurable. -/
theorem source_marfer_terminal
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hUI : UniformIntegrable M 1 μ) :
    ∃ L : Ω → ℝ, Integrable L μ ∧ Measurable[⨆ n, ℱ n] L ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) ∧
      (∀ n, μ[L | ℱ n] =ᵐ[μ] M n) ∧
      (∀ X : Ω → ℝ, Integrable X μ →
        (∀ n, μ[X | ℱ n] =ᵐ[μ] M n) → μ[X | ⨆ n, ℱ n] =ᵐ[μ] L) := by
  let _ : MeasureSpace Ω := ⟨μ⟩
  exact closedMartingale_source_terminal_representation μ ℱ M hM hUI

/-- Source lines 2246–2247: martingales bounded in `L^p`, `p > 1` (theorem
`martborLp`), are closed; they satisfy (i), (ii) and (iii). -/
theorem source_marfer_Lp_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    SourceMarferI μ M ∧ SourceMarferII μ ℱ M ∧ UniformIntegrable M 1 μ := by
  obtain ⟨L, hL, hAE, hLp, -⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_theorem ℱ M (Or.inl hM) p hp hBound
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hI : SourceMarferI μ M := by
    refine ⟨L, hL.integrable hp1, hAE, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLp
      (fun n => zero_le) (fun n => ?_)
    exact eLpNorm_le_eLpNorm_of_exponent_le hp1
  have h := source_marfer_equivalence μ ℱ M hM
  exact ⟨hI, h.1.1 hI, h.2.2.1 hI⟩

/-- Source lines 2250–2255, (i)⇒(ii): for `m ≥ n`, `M_n = E(M_m|ℱ_n)`, and by
contraction `E|M_n - E(M_∞|ℱ_n)| = E|E(M_m - M_∞|ℱ_n)| ≤ E|M_m - M_∞| → 0`,
so `M_n = E(M_∞|ℱ_n)`. -/
theorem source_marfer_i_implies_ii
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) :
    (∀ n m, n ≤ m → M n =ᵐ[μ] μ[M m | ℱ n]) ∧
    (∀ n m, n ≤ m →
      (∫ ω, |M n ω - μ[L | ℱ n] ω| ∂μ) = ∫ ω, |μ[M m - L | ℱ n] ω| ∂μ ∧
      (∫ ω, |μ[M m - L | ℱ n] ω| ∂μ) ≤ ∫ ω, |M m ω - L ω| ∂μ) ∧
    (∀ n, μ[L | ℱ n] =ᵐ[μ] M n) := by
  refine ⟨fun n m hnm => (hM.condExp_ae_eq hnm).symm, ?_,
    (closedMartingale_convergence_implies_closed_and_ui μ ℱ M hM L hL hAE hL1).1⟩
  intro n m hnm
  constructor
  · apply integral_congr_ae
    filter_upwards [hM.condExp_ae_eq hnm, condExp_sub (m := ℱ n) (hM.integrable m) hL]
      with ω h1 h2
    simp only [h2, Pi.sub_apply, h1]
  · exact integral_abs_condExp_le (m := ℱ n) (M m - L)

/-- Source lines 2257–2261, (ii)⇒(i): a closed martingale is a submartingale
bounded in L¹, hence (theorem `doobsousmartborL1`, here through the source
upcrossing proof) converges a.s. to some `M_∞ ∈ L¹`; being u.i., it converges
in L¹. -/
theorem source_marfer_ii_implies_i
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (X : Ω → ℝ) (hX : Integrable X μ) (hClosed : ∀ n, μ[X | ℱ n] =ᵐ[μ] M n) :
    Submartingale M ℱ μ ∧
    BddAbove (Set.range fun n => ∫ ω, |M n ω| ∂μ) ∧
    UniformIntegrable M 1 μ ∧
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) := by
  have hSub : Submartingale M ℱ μ := hM.submartingale
  have hBdd : BddAbove (Set.range fun n => ∫ ω, |M n ω| ∂μ) := by
    refine ⟨∫ ω, |X ω| ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc (∫ ω, |M n ω| ∂μ) = ∫ ω, |μ[X | ℱ n] ω| ∂μ :=
          integral_congr_ae ((hClosed n).mono fun ω h => by simp only [h])
      _ ≤ ∫ ω, |X ω| ∂μ := integral_abs_condExp_le X
  have hUI := closedMartingale_uniformIntegrable_of_closed μ ℱ M X hX hClosed
  obtain ⟨-, -, -, -, L, hL, hAE⟩ :=
    source_submartingale_L1_bounded_convergence_via_upcrossings μ ℱ M hSub hBdd
  refine ⟨hSub, hBdd, hUI, L, hL, hAE, ?_⟩
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hSub.integrable n).aestronglyMeasurable)
    (memLp_one_iff_integrable.mpr hL) hUI.1 hAE

/-! ### The source's de La Vallée Poussin + conditional Jensen chain -/

theorem source_toNNReal_abs (x : ℝ) : (|x|).toNNReal = ‖x‖₊ := by
  ext
  simp [Real.coe_toNNReal, abs_nonneg, Real.norm_eq_abs]

/-- Source lines 2263–2269: for `X ∈ L¹`, the singleton `{X}` is u.i., so by the
de La Vallée Poussin criterion there is `φ : ℝ₊ → ℝ₊` convex and increasing
with `φ(x)/x → +∞` and `φ(|X|) ∈ L¹`. -/
theorem source_singleton_valleePoussin_potential
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Integrable X μ) :
    ProSto.Basics.SourceUIDefinition μ (fun _ : Unit => X) ∧
    ∃ φ : ℝ≥0 → ℝ≥0, Measurable φ ∧ Monotone φ ∧
      ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ)) ∧
      Tendsto (fun x => φ x / x) atTop atTop ∧
      (∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂μ) ≤ 1 ∧
      Integrable (fun ω => (φ ‖X ω‖₊ : ℝ)) μ := by
  have hUI : ProSto.Basics.SourceUIDefinition μ (fun _ : Unit => X) :=
    ProSto.Basics.source_ui_finite_family μ (fun _ : Unit => X) (fun _ => hX)
  obtain ⟨φ, hm, hmono, hconv, -, hsuper, hmom⟩ :=
    ProSto.Basics.source_ui_definition_implies_potential μ (fun _ : Unit => X)
      (fun _ => hX.aemeasurable) hUI
  have hmom' : (∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂μ) ≤ 1 := by
    simpa using hmom
  refine ⟨hUI, φ, hm, hmono, hconv, hsuper, hmom', ?_⟩
  have hfm : AEMeasurable (fun ω => (φ ‖X ω‖₊ : ℝ≥0∞)) μ :=
    (hm.comp_aemeasurable hX.aemeasurable.nnnorm).coe_nnreal_ennreal
  have h := integrable_toReal_of_lintegral_ne_top hfm
    (lt_of_le_of_lt hmom' ENNReal.one_lt_top).ne
  simpa using h

theorem source_potential_lowerSemicontinuousOn (φ : ℝ≥0 → ℝ≥0) (hmono : Monotone φ)
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ))) :
    LowerSemicontinuousOn (fun x : ℝ => (φ x.toNNReal : ℝ)) (Set.Ici 0) := by
  intro x hx
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h0 | hpos
  · subst h0
    intro y hy
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine lt_of_lt_of_le hy ?_
    exact NNReal.coe_le_coe.mpr (hmono (Real.toNNReal_le_toNNReal (Set.mem_Ici.mp hz)))
  · have hint : x ∈ interior (Set.Ici (0 : ℝ)) := by
      rw [interior_Ici]; exact hpos
    have hcont := (hconv.continuousOn_interior).continuousAt
      (isOpen_interior.mem_nhds hint)
    exact hcont.continuousWithinAt.lowerSemicontinuousWithinAt

/-- Source lines 2270–2275: for every sub-σ-algebra `𝒢 = ℱ_i`, with
`Y_i = E(X | ℱ_i)`, the chain
`E φ(|Y_i|) ≤ E φ(E(|X| | ℱ_i)) ≤ E E(φ(|X|) | ℱ_i) = E φ(|X|)`
(conditional Jensen for the convex increasing `φ`). -/
theorem source_condExp_valleePoussin_jensen_chain
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ι → MeasurableSpace Ω) (hG : ∀ i, G i ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X μ)
    (φ : ℝ≥0 → ℝ≥0) (hmono : Monotone φ)
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ)))
    (hφX : Integrable (fun ω => (φ ‖X ω‖₊ : ℝ)) μ) (i : ι) :
    (∫⁻ ω, (φ ‖μ[X | G i] ω‖₊ : ℝ≥0∞) ∂μ) ≤
        ∫⁻ ω, (φ (μ[fun ω => |X ω| | G i] ω).toNNReal : ℝ≥0∞) ∂μ ∧
    (∫⁻ ω, (φ (μ[fun ω => |X ω| | G i] ω).toNNReal : ℝ≥0∞) ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (μ[fun ω => (φ ‖X ω‖₊ : ℝ) | G i] ω) ∂μ ∧
    (∫⁻ ω, ENNReal.ofReal (μ[fun ω => (φ ‖X ω‖₊ : ℝ) | G i] ω) ∂μ) =
        ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂μ := by
  refine ⟨?_, ?_, ?_⟩
  · apply lintegral_mono_ae
    filter_upwards [abs_condExp_ae_le_condExp_abs (μ := μ) (m := G i) X] with ω h
    refine ENNReal.coe_le_coe.mpr (hmono ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal']
    exact le_trans h (le_max_left _ _)
  · let φ' : ℝ → ℝ := fun x => (φ x.toNNReal : ℝ)
    have hcomp : φ' ∘ (fun ω => |X ω|) = fun ω => (φ ‖X ω‖₊ : ℝ) := by
      funext ω; simp only [φ', Function.comp, source_toNNReal_abs]
    have hJ := hconv.map_condExp_le (hG i)
      (source_potential_lowerSemicontinuousOn φ hmono hconv)
      (Eventually.of_forall fun ω => Set.mem_Ici.mpr (abs_nonneg (X ω)))
      isClosed_Ici hX.abs (by rw [hcomp]; exact hφX)
    rw [hcomp] at hJ
    apply lintegral_mono_ae
    filter_upwards [hJ] with ω h
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h
  · rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
      (condExp_nonneg (Eventually.of_forall fun ω => NNReal.coe_nonneg _)),
      integral_condExp (hG i), ofReal_integral_eq_lintegral_ofReal hφX
      (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    simp

/-- Source lines 2262–2278: for every family `(ℱ_i)` of sub-σ-algebras and every
`X ∈ L¹`, the family `Y_i = E(X | ℱ_i)` is u.i.: `E φ(|Y_i|) ≤ E φ(|X|)`, a
finite bound independent of `i`, so the de La Vallée Poussin criterion applies
(both in the course's sense and in Mathlib's sense). -/
theorem source_condExp_family_uniformIntegrable
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ι → MeasurableSpace Ω) (hG : ∀ i, G i ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X μ) :
    (∃ φ : ℝ≥0 → ℝ≥0, Measurable φ ∧ Monotone φ ∧
      ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ)) ∧
      Tendsto (fun x => φ x / x) atTop atTop ∧
      (∀ i, (∫⁻ ω, (φ ‖μ[X | G i] ω‖₊ : ℝ≥0∞) ∂μ) ≤ ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂μ) < ∞) ∧
    ProSto.Basics.SourceUIValleePoussin μ (fun i => μ[X | G i]) ∧
    ProSto.Basics.SourceUIDefinition μ (fun i => μ[X | G i]) ∧
    UniformIntegrable (fun i => μ[X | G i]) 1 μ := by
  obtain ⟨-, φ, hm, hmono, hconv, hsuper, hmom, hφX⟩ :=
    source_singleton_valleePoussin_potential μ X hX
  have hbound : ∀ i, (∫⁻ ω, (φ ‖μ[X | G i] ω‖₊ : ℝ≥0∞) ∂μ) ≤ ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂μ := by
    intro i
    obtain ⟨h1, h2, h3⟩ :=
      source_condExp_valleePoussin_jensen_chain μ G hG X hX φ hmono hconv hφX i
    exact (h1.trans h2).trans h3.le
  have hfin : (∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂μ) < ∞ := lt_of_le_of_lt hmom ENNReal.one_lt_top
  have hVP : ProSto.Basics.SourceUIValleePoussin μ (fun i => μ[X | G i]) :=
    ⟨φ, hm, hsuper, lt_of_le_of_lt (iSup_le hbound) hfin⟩
  exact ⟨⟨φ, hm, hmono, hconv, hsuper, hbound, hfin⟩, hVP,
    ProSto.Basics.source_ui_valleePoussin_implies_definition μ _ hVP,
    closedMartingale_uniformIntegrable_condExp μ G hG X hX⟩

/-- Source lines 2318–2319, (i)⇒(iii): L¹ convergence implies u.i. -/
theorem source_marfer_i_implies_iii
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) :
    UniformIntegrable M 1 μ :=
  (closedMartingale_convergence_implies_closed_and_ui μ ℱ M hM L hL hAE hL1).2

/-- Source lines 2321–2322, (iii)⇒(i): u.i. gives boundedness in L¹, hence (i)
by theorem `doobsousmartborL1`. -/
theorem source_marfer_iii_implies_i
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hUI : UniformIntegrable M 1 μ) :
    BddAbove (Set.range fun n => ∫ ω, |M n ω| ∂μ) ∧ SourceMarferI μ M :=
  ⟨closedMartingale_abs_integrals_bddAbove_of_uniformIntegrable μ M hM.integrable hUI,
    closedMartingale_source_limit_of_uniformIntegrable μ ℱ M hM hUI⟩

/-- Source lines 2324–2333: under (i)–(ii), `M_∞` is (a.s. equal to) an
`ℱ_∞`-measurable variable, `E(X 1_B) = E(M_n 1_B) = E(M_∞ 1_B)` for
`B ∈ ℱ_n`, this extends from `⋃ ℱ_n` to `ℱ_∞ = σ(⋃ ℱ_n)` (monotone classes),
and therefore `M_∞ = E(X | ℱ_∞)`. -/
theorem source_marfer_terminal_identification
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (X L : Ω → ℝ) (hX : Integrable X μ) (hL : Integrable L μ)
    (hClosed : ∀ n, μ[X | ℱ n] =ᵐ[μ] M n)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) :
    AEStronglyMeasurable[⨆ n, ℱ n] L μ ∧
    (∀ n B, MeasurableSet[ℱ n] B →
      ∫ ω in B, X ω ∂μ = ∫ ω in B, M n ω ∂μ ∧ ∫ ω in B, M n ω ∂μ = ∫ ω in B, L ω ∂μ) ∧
    (∀ A, MeasurableSet[⨆ n, ℱ n] A → ∫ ω in A, X ω ∂μ = ∫ ω in A, L ω ∂μ) ∧
    μ[X | ⨆ n, ℱ n] =ᵐ[μ] L := by
  let _ : MeasureSpace Ω := ⟨μ⟩
  have hmeas := stoppingUI_terminal_aestronglyMeasurable μ ℱ M hM.stronglyAdapted L hAE
  have hLclosed := (closedMartingale_convergence_implies_closed_and_ui μ ℱ M hM L hL hAE hL1).1
  have hfin : ∀ n B, MeasurableSet[ℱ n] B →
      ∫ ω in B, X ω ∂μ = ∫ ω in B, M n ω ∂μ ∧ ∫ ω in B, M n ω ∂μ = ∫ ω in B, L ω ∂μ := by
    intro n B hB
    constructor
    · rw [← setIntegral_condExp (ℱ.le n) hX hB]
      exact setIntegral_congr_ae (ℱ.le n B hB) ((hClosed n).mono fun ω h _ => h)
    · rw [← setIntegral_condExp (ℱ.le n) hL hB]
      exact setIntegral_congr_ae (ℱ.le n B hB) ((hLclosed n).mono fun ω h _ => h.symm)
  refine ⟨hmeas, hfin, ?_, closedMartingale_terminal_ae_eq_condExp μ ℱ M hM X L hX hL
    hClosed hAE hL1⟩
  intro A hA
  exact closedMartingale_setIntegral_eq_terminal μ ℱ X L hX hL
    (fun n B hB => (hfin n B hB).1.trans (hfin n B hB).2) A hA

end ProSto.Martingales
