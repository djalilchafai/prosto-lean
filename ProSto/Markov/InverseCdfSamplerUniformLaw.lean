import ProSto.Markov.InverseCdfCumulativeIntervalLength
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Uniform measure of inverse-CDF sampler fibres

Source: `ch-markov.tex`, proof of `construct-cm`, lines 1084–1097. The sampler
assigns consecutive cumulative-mass intervals to the values of the state.
On the subtype `↑unitInterval`, this module identifies a positive-index fibre as the
interval between its neighboring cumulative masses and calculates its uniform
measure. The selected endpoint values are handled separately in the zero
fibre; the interval's singleton endpoints have measure zero.
-/

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace ProSto.Markov

private theorem inverseCdfCumulativeMass_le_one
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) :
    inverseCdfCumulativeMass p m ≤ 1 := by
  unfold inverseCdfCumulativeMass
  calc
    _ ≤ ∑' k, p k := ENNReal.sum_le_tsum _
    _ = 1 := hp

private theorem inverseCdfCumulativeMass_toReal_mem_unitInterval
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) :
    inverseCdfRealCumulativeMass p m ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact ENNReal.toReal_nonneg
  · apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
    simpa only [ENNReal.ofReal_one] using inverseCdfCumulativeMass_le_one p hp m

private noncomputable def inverseCdfCumulativePoint
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) : ↑unitInterval :=
  ⟨inverseCdfRealCumulativeMass p m,
    inverseCdfCumulativeMass_toReal_mem_unitInterval p hp m⟩

/-- On `[0,1]`, the fibre at a positive index is the interval `(F(m−1),F(m)]`.
Restricting to the closed unit interval makes the sampler's arbitrary outer
extension irrelevant; its values at 0 and 1 can affect only null endpoints. -/
theorem inverseCdfSampler_unitInterval_positive_fiber
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) (hm : 0 < m) :
    {u : ↑unitInterval | inverseCdfSamplerFromMass p hp u.val = m} =
      Set.Ioc (inverseCdfCumulativePoint p hp (m - 1))
        (inverseCdfCumulativePoint p hp m) ∩ Set.Iio 1 := by
  ext u
  change u.val ∈ {x : ℝ | inverseCdfSamplerFromMass p hp x = m} ↔ _
  rw [inverseCdfSamplerFromMass_fiber_of_pos p hp m hm]
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_Ioc,
    Set.mem_Iio]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, hprev, hcurr⟩
    exact ⟨⟨hprev, hcurr⟩, hu1⟩
  · rintro ⟨hprev, hcurr⟩
    have hprevReal : inverseCdfRealCumulativeMass p (m - 1) < u.val := by
      exact_mod_cast hprev.1
    have hcurrReal : u.val ≤ inverseCdfRealCumulativeMass p m := by
      exact_mod_cast hprev.2
    have hnonneg : 0 ≤ inverseCdfRealCumulativeMass p (m - 1) :=
      ENNReal.toReal_nonneg
    exact ⟨⟨lt_of_le_of_lt hnonneg hprevReal, hcurr⟩, hprevReal, hcurrReal⟩

/-- The uniform probability of a positive sampler fibre equals its prescribed
atom mass. -/
theorem unitInterval_volume_inverseCdf_positive_fiber
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) (hm : 0 < m) :
    (volume : Measure ↑unitInterval)
      {u | inverseCdfSamplerFromMass p hp u.val = m} =
        ENNReal.ofReal (p m).toReal := by
  rw [inverseCdfSampler_unitInterval_positive_fiber p hp m hm]
  have hAE : (Set.Ioc (inverseCdfCumulativePoint p hp (m - 1))
      (inverseCdfCumulativePoint p hp m) ∩ Set.Iio (1 : ↑unitInterval)) =ᵐ[volume]
      Set.Ioc (inverseCdfCumulativePoint p hp (m - 1))
        (inverseCdfCumulativePoint p hp m) := by
    have hnull : (volume : Measure ↑unitInterval)
        ({(1 : ↑unitInterval)} : Set ↑unitInterval) = 0 := by
      simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
    apply propext
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc]
    constructor
    · exact And.left
    · rintro ⟨hprev, hcurr⟩
      refine ⟨⟨hprev, hcurr⟩, ?_⟩
      have hle : u ≤ (1 : ↑unitInterval) := le_trans hcurr
        (inverseCdfCumulativePoint p hp m).property.2
      exact lt_of_le_of_ne hle (by simpa using hu)
  rw [measure_congr hAE, unitInterval.volume_Ioc]
  simpa [inverseCdfCumulativePoint] using
    congrArg ENNReal.ofReal (inverseCdfRealCumulativeMass_intervalLength p hp m hm)

/-- The zero fibre is the initial cumulative interval, with the arbitrary
source convention at the right endpoint added as one null singleton. -/
theorem inverseCdfSampler_unitInterval_zero_fiber
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) :
    {u : ↑unitInterval | inverseCdfSamplerFromMass p hp u.val = 0} =
      Set.Iic (inverseCdfCumulativePoint p hp 0) ∪ {(1 : ↑unitInterval)} := by
  ext u
  have hfiber := congrArg (fun s : Set ℝ => u.val ∈ s)
    (inverseCdfSamplerFromMass_zero_fiber p hp)
  have hiff : inverseCdfSamplerFromMass p hp u.val = 0 ↔
      ((u.val ≤ 0 ∨ 1 ≤ u.val) ∨
        (0 < u.val ∧ u.val < 1 ∧
          u.val ≤ inverseCdfRealCumulativeMass p 0)) := by
    exact Iff.of_eq (by simpa only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic,
      Set.mem_Ici] using hfiber)
  change inverseCdfSamplerFromMass p hp u.val = 0 ↔
    (u.val ≤ inverseCdfRealCumulativeMass p 0 ∨ u = (1 : ↑unitInterval))
  rw [hiff]
  constructor
  · rintro ((hnonpos | hone) | ⟨hu0, hu1, hcum⟩)
    · left
      exact le_trans hnonpos (ENNReal.toReal_nonneg)
    · right
      have huone : u.val = 1 := le_antisymm u.property.2 hone
      exact Subtype.ext huone
    · exact Or.inl hcum
  · rintro (hle | hone)
    · by_cases huzero : u.val = 0
      · exact Or.inl (Or.inl (by simp [huzero]))
      · by_cases huone : u.val = 1
        · exact Or.inl (Or.inr (by linarith [huone]))
        · have hu0 : 0 < u.val := lt_of_le_of_ne u.property.1 (by simpa [eq_comm] using huzero)
          have hu1 : u.val < 1 := lt_of_le_of_ne u.property.2 (by simpa [eq_comm] using huone)
          exact Or.inr ⟨hu0, hu1, hle⟩
    · exact Or.inl (Or.inr (by simp [hone]))

/-- The uniform mass of the zero fibre is `p 0`; its extra right endpoint has
measure zero by the canonical unit-interval measure. -/
theorem unitInterval_volume_inverseCdf_zero_fiber
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) :
    (volume : Measure ↑unitInterval)
      {u | inverseCdfSamplerFromMass p hp u.val = 0} = ENNReal.ofReal (p 0).toReal := by
  rw [inverseCdfSampler_unitInterval_zero_fiber p hp]
  have hAE : (Set.Iic (inverseCdfCumulativePoint p hp 0) ∪
      {(1 : ↑unitInterval)}) =ᵐ[volume]
      Set.Iic (inverseCdfCumulativePoint p hp 0) := by
    have hnull : (volume : Measure ↑unitInterval)
        ({(1 : ↑unitInterval)} : Set ↑unitInterval) = 0 := by
      simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
    apply propext
    simp only [Set.mem_union, Set.mem_singleton_iff]
    have hne : u ≠ (1 : ↑unitInterval) := by simpa using hu
    simp [hne]
  rw [measure_congr hAE, unitInterval.volume_Iic]
  have hzero : inverseCdfRealCumulativeMass p 0 = (p 0).toReal := by
    simp [inverseCdfRealCumulativeMass, inverseCdfCumulativeMass]
  simpa [inverseCdfCumulativePoint] using congrArg ENNReal.ofReal hzero

/-- The inverse-CDF sampler restricted to the source interval `[0,1]`. -/
noncomputable def inverseCdfSamplerOnUnitInterval
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (u : ↑unitInterval) : ℕ :=
  inverseCdfSamplerFromMass p hp u.val

/-- The discrete law specified by the atom masses `p`. -/
noncomputable def inverseCdfMassLaw (p : ℕ → ℝ≥0∞) : Measure ℕ :=
  Measure.sum (fun m => p m • Measure.dirac m)

private theorem inverseCdfMass_ne_top
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) : p m ≠ ∞ := by
  apply ne_of_lt
  have hle : p m ≤ ∑' k, p k := ENNReal.le_tsum m
  rw [hp] at hle
  exact lt_of_le_of_lt hle ENNReal.one_lt_top

/-- The sampler pushes uniform measure on `[0,1]` to the prescribed discrete
probability law. The endpoint values chosen by the source affect only null
singletons. -/
theorem map_inverseCdfSamplerOnUnitInterval_eq_massLaw
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) :
    Measure.map (inverseCdfSamplerOnUnitInterval p hp) (volume : Measure ↑unitInterval) =
      inverseCdfMassLaw p := by
  apply Measure.ext_of_singleton
  intro m
  have hmeas : Measurable (inverseCdfSamplerOnUnitInterval p hp) := by
    change Measurable (fun u : ↑unitInterval => inverseCdfSamplerFromMass p hp u.val)
    exact (measurable_inverseCdfSamplerFromMass p hp).comp measurable_subtype_coe
  rw [Measure.map_apply hmeas (measurableSet_singleton m)]
  rw [inverseCdfMassLaw, Measure.sum_apply _ (measurableSet_singleton m)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  have hsum : (∑' i, p i * ({m} : Set ℕ).indicator 1 i) = p m := by
    rw [tsum_eq_single m]
    · simp
    · intro i hi
      simp [hi]
  rw [hsum]
  by_cases hm : m = 0
  · subst m
    change (volume : Measure ↑unitInterval)
      {u | inverseCdfSamplerFromMass p hp u.val = 0} = p 0
    rw [unitInterval_volume_inverseCdf_zero_fiber p hp]
    exact ENNReal.ofReal_toReal (inverseCdfMass_ne_top p hp 0)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    change (volume : Measure ↑unitInterval)
      {u | inverseCdfSamplerFromMass p hp u.val = m} = p m
    rw [unitInterval_volume_inverseCdf_positive_fiber p hp m hmpos]
    exact ENNReal.ofReal_toReal (inverseCdfMass_ne_top p hp m)

end ProSto.Markov
