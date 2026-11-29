import ProSto.Brownian.BrownianSourceScalarExistence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! Measurable Hölder constants for all horizons and subcritical exponents on one
common event in the source Kolmogorov theorem. -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Brownian

private theorem common_dense_constants {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → E) (p ε : ℝ) (hm : SourceKolmogorovModification P X Y p ε)
    (hD : ∀ s t, AEMeasurable (fun ω => edist (Y s ω) (Y t ω)) P) :
    ∃ C : ℕ → ℝ → Ω → ℝ≥0, (∀ n γ, Measurable (C n γ)) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ γ : ℝ, 0 < γ → γ < ε/p →
        ∀ s t : ℝ≥0, s ≤ n → t ≤ n →
          edist (Y s ω) (Y t ω) ≤ C n γ ω * edist s t ^ γ := by
  let I (n : ℕ) := Iic (n : ℝ≥0)
  choose D hcount hdense using fun n : ℕ => exists_countable_dense (I n)
  have count (n : ℕ) : Countable (D n) := (hcount n).to_subtype
  let u (n : ℕ) (i : D n) : ℝ≥0 := i.1.1
  let Δ (n : ℕ) (i j : D n) := fun ω => edist (Y (u n i) ω) (Y (u n j) ω)
  let δ (n : ℕ) (i j : D n) := (hD (u n i) (u n j)).mk (Δ n i j)
  have hd (n : ℕ) (i j : D n) : Measurable (δ n i j) := (hD _ _).measurable_mk
  have he : ∀ᵐ ω ∂P, ∀ n (i j : D n), δ n i j ω = Δ n i j ω := by
    apply ae_all_iff.mpr
    intro n
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hD _ _).ae_eq_mk.symm
  let K (n : ℕ) (γ : ℝ) (ω : Ω) := ⨆ i : D n, ⨆ j : D n,
    δ n i j ω / edist (u n i) (u n j)^γ
  refine ⟨fun n γ ω => (K n γ ω).toNNReal, fun n γ => ?_, ?_⟩
  · exact (Measurable.iSup fun i => Measurable.iSup fun j =>
      (hd n i j).div_const _).ennreal_toNNReal
  · filter_upwards [hm.holder_paths, he] with ω hω heq n γ hγ hγp
    let f (z : I n) := Y z.1 ω
    have hf : Continuous f := (hm.continuous ω).comp continuous_subtype_val
    obtain ⟨C, hC⟩ := hω n γ hγ hγp
    have hc : HolderWith C γ.toNNReal f := by
      intro s t
      rw [Real.coe_toNNReal _ hγ.le]
      exact hC s t s.2 t.2
    have eqK : K n γ ω = kolconDenseHolderSup (D n) γ f := by simp [K, heq, Δ, f, u, kolconDenseHolderSup, Subtype.edist_eq]
    have hfin : kolconDenseHolderSup (D n) γ f ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (kolconDenseHolderSup_le (D n) γ hγ f C hc)
    have hh := kolconDenseHolderSup_controls (D n) (hdense n) γ hγ f hf hfin
    intro s t hs ht
    rw [eqK]
    have bound := hh (⟨s, hs⟩ : I n) (⟨t, ht⟩ : I n)
    rw [Real.coe_toNNReal _ hγ.le] at bound
    exact bound

/-- A single measurable family of constants works on one full-measure event
simultaneously in the time horizon, the Hölder exponent and the pair of times. -/
theorem kolmogorov_source_common_constants
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E) (p ε c : ℝ) (hp : 1 ≤ p) (hε : 0 < ε) (hc : 0 < c)
    (hX : ∀ t, Measurable (X t))
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω - X t ω‖^p) P ∧
      (∫ ω, ‖X s ω - X t ω‖^p ∂P) ≤ c * |(s : ℝ) - (t : ℝ)|^(1+ε)) :
    ∃ (Y : ℝ≥0 → Ω → E) (C : ℝ≥0 → ℝ → Ω → ℝ≥0),
      SourceKolmogorovModification P X Y p ε ∧
      (∀ t, P {ω | Y t ω = X t ω} = 1) ∧
      (∀ T γ, Measurable (C T γ)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < ε/p →
        ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          ‖Y s ω - Y t ω‖ ≤ (C T γ ω : ℝ) * |(s : ℝ)-(t : ℝ)|^γ) ∧
      (HasIndepIncrements X P → HasIndepIncrements Y P) := by
  obtain ⟨Y, hm⟩ := kolcon_full_source_theorem P X p ε c hp hε hc hX hM
  have hp₀ := zero_lt_one.trans_le hp
  have hD (s t : ℝ≥0) : AEMeasurable (fun ω => edist (Y s ω) (Y t ω)) P := by
    have hF := (hM s t).1.aestronglyMeasurable.aemeasurable
    have hR := (Real.continuous_rpow_const (one_div_nonneg.mpr hp₀.le)).measurable.comp_aemeasurable hF
    have hN : AEMeasurable (fun ω => ‖X s ω-X t ω‖) P := by
      simpa only [Function.comp_def, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp₀.ne',
        Real.rpow_one] using hR
    apply (ENNReal.measurable_ofReal.comp_aemeasurable hN).congr
    filter_upwards [hm.ae_eq s, hm.ae_eq t] with ω hs ht
    simp only [hs, ht, edist_dist, dist_eq_norm, Function.comp_apply]
  obtain ⟨D, hDm, hDall⟩ := common_dense_constants P X Y p ε hm hD
  refine ⟨Y, fun T => D ⌈(T : ℝ)⌉₊, hm, ?_, fun T => hDm _, ?_, ?_⟩
  · intro t
    have he : {ω | Y t ω = X t ω} =ᵐ[P] univ := by
      filter_upwards [hm.ae_eq t] with ω hω
      simp [hω]
    rw [measure_congr he, measure_univ]
  · filter_upwards [hDall] with ω hω T γ hγ hγp s t hs ht
    have hT : T ≤ (⌈(T : ℝ)⌉₊ : ℕ) := by exact_mod_cast Nat.le_ceil (T : ℝ)
    have hh := hω _ γ hγ hγp s t (hs.trans hT) (ht.trans hT)
    have hreal := ENNReal.toReal_mono (by finiteness) hh
    simpa [edist_dist, dist_eq_norm, NNReal.dist_eq, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using hreal
  · intro hi n t ht
    apply (hi n t ht).congr
    intro i
    filter_upwards [hm.ae_eq (t i.succ), hm.ae_eq (t i.castSucc)] with ω hs hl
    rw [hs, hl]

/-- Concrete nondegenerate example for the introductory compatibility remark.
For p=4 and ε=1 the Gaussian increment moment equals a constant times |s−t|². -/
theorem kolmogorov_source_independent_continuous_example :
    let X := brownianSourceScalarModel
    let P := preBrownianNormalProduct
    HasIndepIncrements X P ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
    HasLaw (X 1) (gaussianReal 0 1) P ∧
    ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^(4 : ℝ)) P ∧
      (∫ ω, ‖X s ω-X t ω‖^(4 : ℝ) ∂P) =
        brownianStandardAbsMoment 4 * |(s : ℝ)-(t : ℝ)|^(2 : ℝ) := by
  have h := brownianSourceScalarModel_isBrownian.toIsPreBrownianReal
  refine ⟨h.hasIndepIncrements, brownianSourceScalarModel_modification.continuous,
    brownianSourceScalarModel_time_one_law, fun s t => ?_⟩
  simpa only [show (4 : ℝ)/2 = 2 by norm_num] using
    preBrownian_increment_absolute_moment h 4 (by norm_num) s t

end ProSto.Brownian
