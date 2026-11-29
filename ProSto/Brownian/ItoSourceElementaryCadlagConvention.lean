import ProSto.Brownian.ItoSourceElementaryProductEnergy
import Mathlib.Topology.Order.Cadlag

/-! Adapted càdlàg elementary representatives use [s,t), whereas the
predictable elementary time×probability representative uses (s,t].
Their raw endpoint values are not identified: their actual product-measure
AE equality is derived from the countable null deterministic endpoint set. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
attribute [local instance] Classical.propDecidable

private def itoSourceRightStep (s : ℝ≥0) (c : ℝ) (t : ℝ≥0) : ℝ :=
  if s ≤ t then c else 0

private lemma itoSourceRightStep_cadlag (s : ℝ≥0) (c : ℝ) :
    IsCadlag (itoSourceRightStep s c) := by
  constructor
  · intro t
    by_cases hst : s ≤ t
    · have he : ∀ᶠ x in 𝓝[Ioi t] t, c = itoSourceRightStep s c x := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [itoSourceRightStep, ite_eq_left (hst.trans hx.le)]
      change Tendsto (itoSourceRightStep s c) (𝓝[Ioi t] t) (𝓝 (itoSourceRightStep s c t))
      rw [show itoSourceRightStep s c t = c by simp [itoSourceRightStep, hst]]
      exact tendsto_const_nhds.congr' he
    · have he : ∀ᶠ x in 𝓝[Ioi t] t, (0 : ℝ) = itoSourceRightStep s c x := by
        filter_upwards [(eventually_lt_nhds (lt_of_not_ge hst)).filter_mono nhdsWithin_le_nhds] with x hx
        simp only [itoSourceRightStep, ite_eq_right (not_le.mpr hx)]
      change Tendsto (itoSourceRightStep s c) (𝓝[Ioi t] t) (𝓝 (itoSourceRightStep s c t))
      rw [show itoSourceRightStep s c t = 0 by simp [itoSourceRightStep, hst]]
      exact tendsto_const_nhds.congr' he
  · intro t
    by_cases hts : t ≤ s
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [itoSourceRightStep, ite_eq_right (not_le.mpr (hx.trans_le hts))]
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(eventually_gt_nhds (lt_of_not_ge hts)).filter_mono nhdsWithin_le_nhds] with x hx
      simp only [itoSourceRightStep, ite_eq_left hx.le]

lemma itoSourceIcoCell_cadlag {s v : ℝ≥0} (hsv : s ≤ v) (c : ℝ) :
    IsCadlag (fun t : ℝ≥0 => if t ∈ Ico s v then c else 0) := by
  have he : (fun t : ℝ≥0 => if t ∈ Ico s v then c else 0) =
      fun t => itoSourceRightStep s c t - itoSourceRightStep v c t := by
    funext t
    by_cases hs : s ≤ t <;> by_cases hv : v ≤ t
    · simp [itoSourceRightStep, hs, hv, not_lt.mpr hv]
    · simp [itoSourceRightStep, hs, hv, lt_of_not_ge hv]
    · exact (hs (hsv.trans hv)).elim
    · simp [itoSourceRightStep, hs, hv]
  rw [he]
  exact (itoSourceRightStep_cadlag s c).continuous_comp₂ (itoSourceRightStep_cadlag v c) continuous_sub

def itoSourceElementaryCadlagIntegrand {Ω : Type*} (τ : ℕ → ℝ≥0)
    (U : ℕ → Ω → ℝ) (n : ℕ) (r : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, if r ∈ Ico (τ i : ℝ) (τ (i+1) : ℝ) then U i ω else 0

lemma itoSourceElementaryCadlagIntegrand_cadlag {Ω : Type*}
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 => itoSourceElementaryCadlagIntegrand τ U n (t : ℝ) ω) := by
  induction n with
  | zero => simpa only [itoSourceElementaryCadlagIntegrand, Finset.range_zero, Finset.sum_empty]
      using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ))).isCadlag
  | succ n ih =>
      have hc := itoSourceIcoCell_cadlag (hτ (Nat.le_succ n)) (U n ω)
      simpa only [itoSourceElementaryCadlagIntegrand, Finset.sum_range_succ, mem_Ico,
        NNReal.coe_le_coe, NNReal.coe_lt_coe] using ih.continuous_comp₂ hc continuous_add

lemma itoSourceElementaryCadlagIntegrand_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable[F (τ i)] (U i)) (n : ℕ) :
    Adapted F (fun t ω => itoSourceElementaryCadlagIntegrand τ U n (t : ℝ) ω) := by
  intro t
  apply Finset.measurable_sum
  intro i hi
  by_cases ht : (t : ℝ) ∈ Ico (τ i : ℝ) (τ (i+1) : ℝ)
  · simp only [ite_eq_left ht]
    exact (hU i).mono (F.mono ht.1) le_rfl
  · simp only [ite_eq_right ht]
    exact measurable_const

/-- Raw elementary endpoint conventions differ, but not as actual
Lebesgue-time × probability equivalence classes. -/
theorem itoSourceElementaryCadlagIntegrand_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (n : ℕ) :
    (fun q : ℝ × Ω => itoSourceElementaryCadlagIntegrand τ U n q.1 q.2) =ᵐ[(volume : Measure ℝ).prod P]
      (fun q => itoSourceElementaryIntegrand τ U n q.1 q.2) := by
  have htime : ∀ᵐ r ∂(volume : Measure ℝ), ∀ i : ℕ, r ≠ (τ i : ℝ) :=
    ae_all_iff.mpr (fun i => by
      apply ae_iff.mpr
      have hs : {r : ℝ | ¬ r ≠ (τ i : ℝ)} = {(τ i : ℝ)} := by ext r; simp
      rw [hs]
      exact measure_singleton (τ i : ℝ))
  have hprod := (measurePreserving_fst : MeasurePreserving (Prod.fst : ℝ × Ω → ℝ)
    ((volume : Measure ℝ).prod P) volume).quasiMeasurePreserving.ae htime
  filter_upwards [hprod] with q hq
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : q.1 ∈ Ico (τ i : ℝ) (τ (i+1) : ℝ) ↔ q.1 ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) := by
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne h.1 (hq i).symm, h.2.le⟩
    · intro h
      exact ⟨h.1.le, lt_of_le_of_ne h.2 (hq (i+1))⟩
  simp only [itoSourceElementaryCell, hmem]

lemma itoSourceElementaryCadlagIntegrand_product_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable (U i)) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    MemLp (fun q : ℝ × Ω => itoSourceElementaryCadlagIntegrand τ U n q.1 q.2) 2
      ((volume : Measure ℝ).prod P) := by
  apply MemLp.ae_eq (hf_Lp := itoSourceElementaryIntegrand_product_memLp τ hτ U hU hU2 n)
  exact (itoSourceElementaryCadlagIntegrand_ae P τ U n).symm

/-- The elementary integral isometry with the actual adapted càdlàg
representative of the source integrand. -/
theorem itoSourceElementarySum_cadlag_product_isometry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable[F (τ i)] (U i)) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    (∫ ω, (itoSourceElementarySum (fun t ω => B t ω j) τ U n ω)^2 ∂P) =
      ∫ q : ℝ × Ω, (itoSourceElementaryCadlagIntegrand τ U n q.1 q.2)^2
        ∂(volume : Measure ℝ).prod P := by
  rw [itoSourceElementarySum_product_isometry hB j τ hτ U hU hU2 n]
  exact integral_congr_ae ((itoSourceElementaryCadlagIntegrand_ae P τ U n).symm.fun_comp (fun x : ℝ => x^2))

end
end ProSto.Brownian
