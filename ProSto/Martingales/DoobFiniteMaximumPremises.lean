import ProSto.Martingales.DoobMaximalInequalityFirstHitSum
import ProSto.Martingales.DoobPowerMomentMonotonicity
import ProSto.Martingales.DoobWeightedMeasureBridge

/-!
# The finite maximum and weighted tail premises for Doob's `Lᵖ` proof

Source: `ch-martingales.tex`, proof of `doobmaxineq` (ii), lines 1554–1563.
The source first uses conditional Jensen to place each coordinate, and hence
the finite maximum, in `Lᵖ`; it then applies item (i) to the maximum event.
This file derives both premises needed by the subsequent Layercake argument.
It assumes the terminal `p`th moment is integrable, as in the finite-moment
branch of the course proof.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The maximum of a positive process through time `n`, defined recursively so
that the finite maximum is visible in subsequent proofs. -/
def doobFiniteMaximum {Ω : Type*} (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => X 0
  | n + 1 => fun ω => max (doobFiniteMaximum X n ω) (X (n + 1) ω)

private theorem doob_finite_maximum_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) :
    ∀ n, Measurable (doobFiniteMaximum X n) := by
  intro n
  induction n with
  | zero =>
      exact (hX 0).mono (ℱ.le 0) |>.measurable
  | succ n ih =>
      exact ih.max ((hX (n + 1)).mono (ℱ.le (n + 1)) |>.measurable)

/-- A finite maximum is in `Lᵖ` under the terminal moment assumption in the
course. The coordinate integrability needed for `MemLp.sup` follows from the
conditional Jensen domination by the integrable conditional terminal moment. -/
theorem doob_finite_maximum_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) (n : ℕ)
    (hMomentN : Integrable (fun ω => X n ω ^ p) μ) :
    MemLp (doobFiniteMaximum X n) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hpenn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpennTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCoordMemLp : ∀ k ≤ n, MemLp (X k) (ENNReal.ofReal p) μ := by
    intro k hkn
    have hMono := positive_submartingale_rpow_moment_mono
      μ ℱ X hX hXnonneg p hp k n hkn hMomentN
    have hPowInt : Integrable (fun ω => X k ω ^ p) μ := hMono.1
    have hNormPowInt : Integrable (fun ω => ‖X k ω‖ ^ p) μ := by
      apply hPowInt.congr
      filter_upwards [hXnonneg k] with ω hω
      simp [Real.norm_eq_abs, abs_of_nonneg hω]
    have hXkStrong : AEStronglyMeasurable (X k) μ :=
      ((hX.1 k).mono (ℱ.le k)).aestronglyMeasurable
    apply (integrable_norm_rpow_iff hXkStrong hpenn0 hpennTop).mp
    simpa [ENNReal.toReal_ofReal hp0.le] using hNormPowInt
  have hMaxMemLp : ∀ j ≤ n, MemLp (doobFiniteMaximum X j) (ENNReal.ofReal p) μ := by
    intro j hj
    induction j with
    | zero =>
        simpa [doobFiniteMaximum] using hCoordMemLp 0 (Nat.zero_le _)
    | succ j ih =>
        have hPrev : MemLp (doobFiniteMaximum X j) (ENNReal.ofReal p) μ := ih (by omega)
        have hLast : MemLp (X (j + 1)) (ENNReal.ofReal p) μ :=
          hCoordMemLp (j + 1) (by omega)
        convert hPrev.sup hLast using 1
        ext ω
        rfl
  exact hMaxMemLp n le_rfl

private theorem doob_crossedBy_eq_finiteMaximum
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
      · rintro ⟨j, hj, hjX⟩
        by_cases hlast : j = n + 1
        · subst j
          exact Or.inr hjX
        · have hjlt : j < n + 2 := Finset.mem_range.mp hj
          have hjle : j ≤ n := by omega
          have hjmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          exact Or.inl ((ih).mp ⟨j, hjmem, hjX⟩)
      · rintro (hprev | hlast)
        · obtain ⟨j, hj, hjX⟩ := (ih).mpr hprev
          exact ⟨j, Finset.mem_range.mpr (by
            have hjlt : j < n + 1 := Finset.mem_range.mp hj
            omega), hjX⟩
        · exact ⟨n + 1, Finset.mem_range.mpr (by omega), hlast⟩

/-- Apply the course's item (i) to the finite maximum, then express its tail
bound using the measure with density `X n`. This supplies the explicit `hTail`
premise of `doob_queue_bound_implies_rpow_moment`. -/
theorem doob_finite_maximum_weighted_tail
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal r * μ {ω | r ≤ doobFiniteMaximum X n ω} ≤
      (μ.withDensity (fun ω => ENNReal.ofReal (X n ω)))
        {ω | r ≤ doobFiniteMaximum X n ω} := by
  have hAdapted : Adapted ℱ X := hX.1.adapted
  have hTailReal : ∀ s : ℝ, 0 < s →
      s * μ.real {ω | s ≤ doobFiniteMaximum X n ω} ≤
        ∫ ω, X n ω * Set.indicator {ω | s ≤ doobFiniteMaximum X n ω}
          (fun _ => (1 : ℝ)) ω ∂μ := by
    intro s hs
    have hEventS := doob_maximal_event_integral_bound μ ℱ X hAdapted
      hXnonneg hX s hs n (hX.2.2 n)
    have hCrossS := doob_crossedBy_eq_finiteMaximum X s n
    rw [hCrossS] at hEventS
    have hBound := hEventS.1
    exact hBound
  have hYmeas : Measurable (doobFiniteMaximum X n) :=
    doob_finite_maximum_measurable ℱ X hX.1 n
  exact doob_real_tail_bound_to_weighted_measure μ (X n) (doobFiniteMaximum X n)
    (hX.2.2 n) (hXnonneg n) hYmeas hTailReal r hr

end ProSto.Martingales
