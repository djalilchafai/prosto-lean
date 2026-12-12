import Mathlib
import ProSto.Markov.InverseCdfMinimum

/-!
# Measurability of the discrete inverse-CDF sampler

Source: `ch-markov.tex`, proof of `construct-cm`, lines 1089–1097. For an
ENNReal probability mass function on `ℕ`, this module regards its finite sums
as real cumulative-distribution values, chooses the first index reached by
`u∈(0,1)`, and sets the sampler to zero at `u=0` and `u=1` as permitted by the
text. Each level set is an interval between consecutive cumulative masses,
with those endpoint conventions included in the zero fibre. The uniform
pushforward identity is a separate next step.
-/

open scoped ENNReal

namespace ProSto.Markov

/-- The real cumulative mass through the source endpoint `m`. -/
noncomputable def inverseCdfRealCumulativeMass (p : ℕ → ℝ≥0∞) (m : ℕ) : ℝ :=
  (inverseCdfCumulativeMass p m).toReal

/-- The inverse-CDF sampler, extended to all real inputs by the source's
arbitrary endpoint choices `f(0)=f(1)=0`. -/
noncomputable def inverseCdfSamplerFromMass
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (u : ℝ) : ℕ :=
  if hu₀ : 0 < u then
    if hu₁ : u < 1 then
      inverseCdfThresholdIndex p (ENNReal.ofReal u) hp
        (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁)
    else 0
  else 0

private theorem inverseCdfCumulativeMass_le_one
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) :
    inverseCdfCumulativeMass p m ≤ 1 := by
  unfold inverseCdfCumulativeMass
  calc
    (∑ k ∈ Finset.range (m + 1), p k) ≤ ∑' k, p k :=
      sum_le_tsum (Finset.range (m + 1))
    _ = 1 := hp

private theorem inverseCdfCumulativeMass_ne_top
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) :
    inverseCdfCumulativeMass p m ≠ ∞ := by
  exact ne_of_lt (lt_of_le_of_lt (inverseCdfCumulativeMass_le_one p hp m)
    ENNReal.one_lt_top)

private theorem inverseCdfRealThreshold_iff
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (u : ℝ) (m : ℕ) :
    u ≤ inverseCdfRealCumulativeMass p m ↔
      ENNReal.ofReal u ≤ inverseCdfCumulativeMass p m := by
  exact (ENNReal.ofReal_le_iff_le_toReal
    (inverseCdfCumulativeMass_ne_top p hp m)).symm

private theorem inverseCdfThresholdIndex_eq_zero_iff
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    inverseCdfThresholdIndex p (ENNReal.ofReal u) hp
      (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) = 0 ↔
      u ≤ inverseCdfRealCumulativeMass p 0 := by
  constructor
  · intro hidx
    have hreach := inverseCdfThresholdIndex_reaches p (ENNReal.ofReal u) hp
      (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁)
    rw [hidx] at hreach
    exact (inverseCdfRealThreshold_iff p hp u 0).mpr hreach
  · intro h
    have hreach : ENNReal.ofReal u ≤ inverseCdfCumulativeMass p 0 :=
      (inverseCdfRealThreshold_iff p hp u 0).mp h
    have hmin := inverseCdfThresholdIndex_le_of_reaches p (ENNReal.ofReal u) hp
      (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) 0 hreach
    exact Nat.eq_zero_of_le_zero hmin

private theorem inverseCdfRealCumulativeMass_monotone
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) :
    Monotone (inverseCdfRealCumulativeMass p) := by
  intro m n hmn
  apply ENNReal.toReal_mono (inverseCdfCumulativeMass_ne_top p hp n)
  unfold inverseCdfCumulativeMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k hk hnot
    positivity

private theorem inverseCdfSampler_interior_reaches
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    u ≤ inverseCdfRealCumulativeMass p
      (inverseCdfSamplerFromMass p hp u) := by
  have hindex : inverseCdfSamplerFromMass p hp u =
      inverseCdfThresholdIndex p (ENNReal.ofReal u) hp
        (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) := by
    simp [inverseCdfSamplerFromMass, hu₀, hu₁]
  rw [hindex]
  exact (inverseCdfRealThreshold_iff p hp u _).mpr
    (inverseCdfThresholdIndex_reaches p (ENNReal.ofReal u) hp
      (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁))

private theorem inverseCdfSampler_interior_before_not_reached
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1)
    (k : ℕ)
    (hk : k < inverseCdfSamplerFromMass p hp u) :
    ¬ u ≤ inverseCdfRealCumulativeMass p k := by
  have hindex : inverseCdfSamplerFromMass p hp u =
      inverseCdfThresholdIndex p (ENNReal.ofReal u) hp
        (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) := by
    simp [inverseCdfSamplerFromMass, hu₀, hu₁]
  rw [hindex] at hk
  intro hle
  have hleENN : ENNReal.ofReal u ≤ inverseCdfCumulativeMass p k :=
    (inverseCdfRealThreshold_iff p hp u k).mp hle
  exact inverseCdfThresholdIndex_before_not_reached p (ENNReal.ofReal u) hp
    (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) k hk hleENN

private theorem inverseCdfSampler_interior_eq_iff
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) {m : ℕ} (hm : 0 < m) :
    inverseCdfSamplerFromMass p hp u = m ↔
      inverseCdfRealCumulativeMass p (m - 1) < u ∧
        u ≤ inverseCdfRealCumulativeMass p m := by
  constructor
  · intro hidx
    have hreach := inverseCdfSampler_interior_reaches p hp u hu₀ hu₁
    rw [hidx] at hreach
    have hprev := inverseCdfSampler_interior_before_not_reached
      p hp u hu₀ hu₁ (m - 1) (by omega)
    exact ⟨lt_of_not_ge hprev, hreach⟩
  · rintro ⟨hprev, hreach⟩
    have hleENN : ENNReal.ofReal u ≤ inverseCdfCumulativeMass p m :=
      (inverseCdfRealThreshold_iff p hp u m).mp hreach
    have hindex_le :
        inverseCdfThresholdIndex p (ENNReal.ofReal u) hp
          (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) ≤ m :=
      inverseCdfThresholdIndex_le_of_reaches p (ENNReal.ofReal u) hp
        (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) m hleENN
    have hsampler_le : inverseCdfSamplerFromMass p hp u ≤ m := by
      simpa [inverseCdfSamplerFromMass, hu₀, hu₁] using hindex_le
    by_contra hne
    have hlt : inverseCdfSamplerFromMass p hp u < m := by omega
    have hprevIdx : inverseCdfSamplerFromMass p hp u ≤ m - 1 := by omega
    have hmono := inverseCdfRealCumulativeMass_monotone p hp hprevIdx
    have hselected := inverseCdfSampler_interior_reaches p hp u hu₀ hu₁
    linarith

/-- At the zero index, the fibre consists of the chosen endpoints and the
initial cumulative interval. -/
theorem inverseCdfSamplerFromMass_zero_fiber
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) :
    {u : ℝ | inverseCdfSamplerFromMass p hp u = 0} =
      Set.Iic 0 ∪ Set.Ici 1 ∪
        {u | 0 < u ∧ u < 1 ∧
          u ≤ inverseCdfRealCumulativeMass p 0} := by
  ext u
  by_cases hu₀ : 0 < u
  · by_cases hu₁ : u < 1
    · have hEq : inverseCdfSamplerFromMass p hp u =
          inverseCdfThresholdIndex p (ENNReal.ofReal u) hp
            (ENNReal.ofReal_pos.mpr hu₀) (ENNReal.ofReal_lt_one.mpr hu₁) := by
        simp [inverseCdfSamplerFromMass, hu₀, hu₁]
      change inverseCdfSamplerFromMass p hp u = 0 ↔
        (u ≤ 0 ∨ 1 ≤ u) ∨ (0 < u ∧ u < 1 ∧
          u ≤ inverseCdfRealCumulativeMass p 0)
      rw [hEq, inverseCdfThresholdIndex_eq_zero_iff p hp u hu₀ hu₁]
      simp [hu₀, hu₁]
    · have hu1 : 1 ≤ u := le_of_not_gt hu₁
      simp [inverseCdfSamplerFromMass, hu₀, hu₁, hu1]
  · have huNonpos : u ≤ 0 := le_of_not_gt hu₀
    simp [inverseCdfSamplerFromMass, hu₀, huNonpos]

/-- For a positive index, its fibre is the interval between the previous and
current cumulative mass, inside the strict threshold interval `(0,1)`. -/
theorem inverseCdfSamplerFromMass_fiber_of_pos
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (m : ℕ) (hm : 0 < m) :
    {u : ℝ | inverseCdfSamplerFromMass p hp u = m} =
      Set.Ioo 0 1 ∩
        {u | inverseCdfRealCumulativeMass p (m - 1) < u ∧
          u ≤ inverseCdfRealCumulativeMass p m} := by
  ext u
  by_cases hu₀ : 0 < u
  · by_cases hu₁ : u < 1
    · change inverseCdfSamplerFromMass p hp u = m ↔
        (0 < u ∧ u < 1) ∧
          inverseCdfRealCumulativeMass p (m - 1) < u ∧
            u ≤ inverseCdfRealCumulativeMass p m
      simpa only [hu₀, hu₁, true_and] using
        inverseCdfSampler_interior_eq_iff p hp u hu₀ hu₁ hm
    · have h0m : 0 ≠ m := by omega
      simp [inverseCdfSamplerFromMass, hu₀, hu₁, h0m]
  · have h0m : 0 ≠ m := by omega
    simp [inverseCdfSamplerFromMass, hu₀, h0m]

/-- The inverse-CDF sampler associated with a countable probability mass
function is measurable. -/
theorem measurable_inverseCdfSamplerFromMass
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) :
    Measurable (inverseCdfSamplerFromMass p hp) := by
  have hfiber (m : ℕ) :
      MeasurableSet {u : ℝ | inverseCdfSamplerFromMass p hp u = m} := by
    by_cases hm : m = 0
    · subst m
      rw [inverseCdfSamplerFromMass_zero_fiber p hp]
      have hinterior : MeasurableSet
          {u : ℝ | 0 < u ∧ u < 1 ∧
            u ≤ inverseCdfRealCumulativeMass p 0} := by
        rw [Set.ofPred_and, Set.ofPred_and]
        exact (measurableSet_lt measurable_const measurable_id).inter
            ((measurableSet_lt measurable_id measurable_const).inter
              (measurableSet_le measurable_id measurable_const))
      exact (measurableSet_Iic.union measurableSet_Ici).union hinterior
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      rw [inverseCdfSamplerFromMass_fiber_of_pos p hp m hmpos]
      exact measurableSet_Ioo.inter
        ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const))
  intro s _hs
  have hfiberUnion :
      (inverseCdfSamplerFromMass p hp) ⁻¹' s =
        ⋃ m ∈ s, {u | inverseCdfSamplerFromMass p hp u = m} := by
    ext u
    simp [Set.mem_preimage]
  rw [hfiberUnion]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hfiber m

end ProSto.Markov
