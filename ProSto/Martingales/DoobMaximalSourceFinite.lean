import ProSto.Martingales.DoobMaximalInfiniteLp
import ProSto.Martingales.DoobMaximalLpMemLp

/-!
# Original-premise finite Doob maximal inequality

Source: `ch-martingales.tex:doobmaxineq`, lines 1490–1600. This stage
assembles the first-hit p=1 argument and both finite p-moment branches.
If the terminal extended moment is infinite the upper bound is immediate;
otherwise it derives terminal integrability, invokes source conditional
Jensen/finite-max integrability, first-hit/layer-cake/Tonelli/Hölder and
self-bound division, then converts back to extended moments.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Exact identification of the first-hit union with the finite maximum. -/
theorem doobSource_crossed_eq_maximum
    {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) :
    doobCrossedBy X r n = {ω | r ≤ doobFiniteMaximum X n ω} := by
  ext ω
  induction n with
  | zero => simp [doobCrossedBy, doobFiniteMaximum]
  | succ n ih =>
      change (∃ j ∈ Finset.range (n + 2), r ≤ X j ω) ↔
        r ≤ max (doobFiniteMaximum X n ω) (X (n + 1) ω)
      rw [le_max_iff]
      constructor
      · rintro ⟨j, hj, hcross⟩
        by_cases hlast : j = n + 1
        · subst j; exact Or.inr hcross
        · have hle : j ≤ n := by have := Finset.mem_range.mp hj; omega
          exact Or.inl (ih.mp ⟨j, Finset.mem_range.mpr (by omega), hcross⟩)
      · rintro (hprev | hlast)
        · obtain ⟨j, hj, hcross⟩ := ih.mpr hprev
          exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hcross⟩
        · exact ⟨n + 1, Finset.mem_range.mpr (by omega), hlast⟩

/-- Source item (i), with the weighted expectation retained, from only the
positive submartingale premise. Coordinate integrability is derived. -/
theorem doobSource_finite_probability_bounds
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    μ.real {ω | r ≤ doobFiniteMaximum X n ω} ≤
        (∫ ω, X n ω * Set.indicator {ω | r ≤ doobFiniteMaximum X n ω}
          (fun _ => (1 : ℝ)) ω ∂μ) / r ∧
      (∫ ω, X n ω * Set.indicator {ω | r ≤ doobFiniteMaximum X n ω}
          (fun _ => (1 : ℝ)) ω ∂μ) / r ≤ (∫ ω, X n ω ∂μ) / r := by
  have h := doob_maximal_event_integral_bound μ ℱ X hX.stronglyAdapted.adapted hNonneg hX r hr n (hX.integrable n)
  rw [doobSource_crossed_eq_maximum] at h
  exact ⟨(le_div_iff₀ hr).mpr (by nlinarith [h.1]), div_le_div_of_nonneg_right h.2 hr.le⟩

/-- Pointwise finite-prefix bounds used in the source lower moment estimate. -/
theorem doobSource_coordinate_le_maximum
    {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (k n : ℕ) (hkn : k ≤ n) :
    X k ω ≤ doobFiniteMaximum X n ω := by
  induction n with
  | zero =>
      have : k = 0 := by omega
      subst k
      rfl
  | succ n ih =>
      by_cases hk : k ≤ n
      · exact (ih hk).trans (le_max_left _ _)
      · have : k = n + 1 := by omega
        subst k
        exact le_max_right _ _

/-- Source item (ii) for every finite horizon, including infinite terminal
moments. No terminal moment integrability is an added assumption. -/
theorem doobSource_finite_moment_bounds
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (Finset.range (n + 1)).sup (fun k => ∫⁻ ω, ENNReal.ofReal (X k ω ^ p) ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ ∧
    (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hYnonneg : 0 ≤ᵐ[μ] doobFiniteMaximum X n := by
    filter_upwards [hNonneg 0] with ω hω
    exact hω.trans (doobSource_coordinate_le_maximum X ω 0 n (Nat.zero_le _))
  constructor
  · apply Finset.sup_le
    intro k hk
    apply lintegral_mono_ae
    filter_upwards [hNonneg k] with ω hω
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hω
      (doobSource_coordinate_le_maximum X ω k n (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) hp0.le)
  · by_cases hInfinite : (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) = ∞
    · rw [hInfinite, ENNReal.mul_top (by positivity : ENNReal.ofReal ((p / (p - 1)) ^ p) ≠ 0)]
      exact le_top
    · have hPowNonneg : 0 ≤ᵐ[μ] (fun ω => X n ω ^ p) :=
        (hNonneg n).mono fun _ h => Real.rpow_nonneg h p
      have hMoment : Integrable (fun ω => X n ω ^ p) μ := by
        refine ⟨(Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (hX.integrable n).aestronglyMeasurable, ?_⟩
        exact (hasFiniteIntegral_iff_ofReal hPowNonneg).mpr (lt_top_iff_ne_top.mpr hInfinite)
      have hMaxMem := doob_finite_maximum_memLp μ ℱ X hX hNonneg p hp n hMoment
      have hMaxInt : Integrable (fun ω => doobFiniteMaximum X n ω ^ p) μ := by
        have h := hMaxMem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        apply (show Integrable (fun ω => ‖doobFiniteMaximum X n ω‖ ^ p) μ by
          simpa [ENNReal.toReal_ofReal hp0.le] using h).congr
        filter_upwards [hYnonneg] with ω hω
        rw [Real.norm_of_nonneg hω]
      rw [← ofReal_integral_eq_lintegral_ofReal hMaxInt (hYnonneg.mono fun _ h => Real.rpow_nonneg h p),
        ← ofReal_integral_eq_lintegral_ofReal hMoment hPowNonneg,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (p / (p - 1)) ^ p)]
      exact ENNReal.ofReal_le_ofReal (doob_maximal_finite_rpow_bound μ ℱ X hX hNonneg p hp n hMoment)

end ProSto.Martingales
