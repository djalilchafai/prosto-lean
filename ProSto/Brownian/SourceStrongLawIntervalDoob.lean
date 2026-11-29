import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import ProSto.Brownian.FrenchBrownianArbitraryInitialNaturalFiltration
import ProSto.Brownian.BmdmSourceConditionalMeans
import ProSto.Brownian.WienerIntegralDoobCountable

/-! The actual continuous interval in the Doob bound of the French Brownian
strong-law proof, and its dyadic specialization. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- Nonnegative pathwise supremum of squares over every real time in [a,b]. -/
noncomputable def intervalSquareSup {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : Icc a b, ENNReal.ofReal ((X t ω)^2)

private theorem intervalSquareSup_dense {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {a b : ℝ≥0} [Nonempty (Icc a b)] {ω : Ω}
    (hc : Continuous (fun t : Icc a b => X t ω)) :
    intervalSquareSup X a b ω =
      ⨆ n : ℕ, ENNReal.ofReal ((X (denseSeq (Icc a b) n) ω)^2) := by
  let g := fun t : Icc a b => ENNReal.ofReal ((X t ω)^2)
  change (⨆ t, g t) = ⨆ n, g (denseSeq (Icc a b) n)
  symm
  rw [← iSup_range']
  exact (denseRange_denseSeq (Icc a b)).ciSup' (ENNReal.continuous_ofReal.comp (hc.pow 2))

private theorem intervalSquareSup_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} [Nonempty (Icc a b)]
    (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t : Icc a b => X t ω)) :
    AEMeasurable (intervalSquareSup X a b) P := by
  have hd := Measurable.iSup (fun n : ℕ =>
    ENNReal.measurable_ofReal.comp ((hm (denseSeq (Icc a b) n)).pow_const 2))
  exact hd.aemeasurable.congr (hc.mono fun _ h => (intervalSquareSup_dense h).symm)

/-- The endpoint b second moment, the Doob estimate for the unnormalized
process and both inequalities of the ratio estimate on arbitrary [a,b]. -/
theorem IsFrenchSourceBrownian.strongLaw_interval_doob
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (a b : ℝ≥0) (ha : 0 < a) (hab : a < b) :
    let X := fun t ω => B t ω 0
    let Y := fun t : ℝ≥0 => fun ω => X t ω/(t : ℝ)
    let A := ∫⁻ ω, intervalSquareSup X a b ω ∂P
    let R := ∫⁻ ω, intervalSquareSup Y a b ω ∂P
    AEMeasurable (intervalSquareSup X a b) P ∧ AEMeasurable (intervalSquareSup Y a b) P ∧
    (∫ ω, (X b ω)^2 ∂P) = (b : ℝ) ∧
    A ≤ ENNReal.ofReal (4 * ∫ ω, (X b ω)^2 ∂P) ∧
    R ≤ ENNReal.ofReal (1/(a : ℝ)^2) * A ∧
    R ≤ ENNReal.ofReal (4*(b : ℝ)/(a : ℝ)^2) := by
  let X := fun t ω => B t ω 0
  let Y := fun t : ℝ≥0 => fun ω => X t ω/(t : ℝ)
  let F := Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable)
  let G : Filtration ℝ≥0 mΩ :=
    ⟨fun u => F (a+u), fun _ _ h => F.mono (add_le_add_right h _), fun u => F.le (a+u)⟩
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
  let d := denseSeq (Icc a b)
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  have hcX := hX.cont.mono fun _ hc => hc.comp (continuous_subtype_val (p := (· ∈ Icc a b)))
  have hcY : ∀ᵐ ω ∂P, Continuous (fun t : Icc a b => Y t ω) := by
    filter_upwards [hcX] with ω hc
    exact hc.div (NNReal.continuous_coe.comp continuous_subtype_val)
      (fun t => ne_of_gt (by exact_mod_cast ha.trans_le t.prop.1))
  have hAm := intervalSquareSup_aemeasurable hm hcX
  have hRm := intervalSquareSup_aemeasurable (X := Y) (fun t => (hm t).div_const _) hcY
  have hM : Martingale X F P := hB.natural_fromStart.coordinate_martingale 0
    (hX.toIsPreBrownianReal.integrable_eval 0)
  have hshift : Martingale (fun u : ℝ≥0 => X (a+u)) G P :=
    ⟨fun u => hM.stronglyMeasurable _, fun _ _ h => hM.condExp_ae_eq (add_le_add_right h a)⟩
  have htime (k : ℕ) : a + ((d k : ℝ≥0) - a) = (d k : ℝ≥0) :=
    add_tsub_cancel_of_le (d k).prop.1
  have hd := sourceWiener_countable_time_doob P G (fun u => X (a+u)) hshift (b-a)
    (fun k : ℕ => (d k : ℝ≥0)-a) (fun k => tsub_le_tsub_right (d k).prop.2 a)
    (fun u => (hX.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval (a+u)).memLp_two)
  simp only [htime, add_tsub_cancel_of_le hab.le] at hd
  have hA : (∫⁻ ω, intervalSquareSup X a b ω ∂P) ≤
      ENNReal.ofReal (4 * ∫ ω, (X b ω)^2 ∂P) := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hd
    exact hcX.mono fun _ hc => intervalSquareSup_dense hc
  have hvar := hX.toIsPreBrownianReal.covariance_eval b b
  rw [covariance_self (hm b).aemeasurable, variance_eq_sub (hX.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval b).memLp_two,
    hX.toIsPreBrownianReal.integral_eval] at hvar
  have h2 : (∫ ω, (X b ω)^2 ∂P) = (b : ℝ) := by simpa [X] using hvar
  have hden : 0 ≤ 1/(a : ℝ)^2 := by positivity
  have hR : (∫⁻ ω, intervalSquareSup Y a b ω ∂P) ≤
      ENNReal.ofReal (1/(a : ℝ)^2) * (∫⁻ ω, intervalSquareSup X a b ω ∂P) := by
    rw [← lintegral_const_mul'' _ hAm]
    apply lintegral_mono
    intro ω
    apply iSup_le
    intro t
    have ht : (a : ℝ) ≤ t.1 := by exact_mod_cast t.prop.1
    have ht2 : (a : ℝ)^2 ≤ (t.1 : ℝ)^2 := sq_le_sq₀ a.coe_nonneg t.1.coe_nonneg |>.mpr ht
    calc
      ENNReal.ofReal ((Y t ω)^2) ≤ ENNReal.ofReal ((1/(a : ℝ)^2)*(X t ω)^2) := by
        apply ENNReal.ofReal_le_ofReal
        change (X t ω/(t.1 : ℝ))^2 ≤ _
        rw [div_pow, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (show 0 < (a : ℝ) from ha)) ht2
      _ = _ := ENNReal.ofReal_mul hden
      _ ≤ ENNReal.ofReal (1/(a : ℝ)^2) * intervalSquareSup X a b ω :=
        mul_le_mul_right (le_iSup (fun t : Icc a b => ENNReal.ofReal ((X t ω)^2)) t) _
  refine ⟨hAm, hRm, h2, hA, hR, ?_⟩
  rw [h2] at hA
  refine hR.trans ((mul_le_mul_right hA _).trans ?_)
  rw [← ENNReal.ofReal_mul hden]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

/-- The dyadic estimate on the same uncountable-time supremum. -/
theorem IsFrenchSourceBrownian.strongLaw_dyadic_interval_doob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (n : ℕ) :
    (∫⁻ ω, intervalSquareSup (fun t ω => B t ω 0/(t : ℝ))
      (2^n) (2^(n+1)) ω ∂P) ≤ ENNReal.ofReal (8/(2 : ℝ)^n) := by
  have ha : 0 < (2 : ℝ≥0)^n := by positivity
  have hab : (2 : ℝ≥0)^n < 2^(n+1) := by rw [pow_succ]; linarith
  have hh := (hB.strongLaw_interval_doob h0 _ _ ha hab).2.2.2.2.2
  refine hh.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  push_cast
  rw [pow_succ]
  field_simp
  ring

end ProSto.Brownian
