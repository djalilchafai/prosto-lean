import ProSto.Basics.ArchivedL4CenteredAverages

/-! The printed Tonelli/summable-fourth-powers argument. This corrected
companion derives finite expectation of the positive series and hence its
almost-sure finiteness. No martingale or Kronecker theorem is used. -/
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem archivedL4Centered_summable_moments_ae (Y : ℕ → Ω → ℝ)
    (hInt : ∀ n, Integrable (fun ω => Y n ω^4) P)
    (hs : Summable (fun n => ∫ ω, Y n ω^4 ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun n => Y n ω^4) ∧ Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Y n ω^4)
  have hF (n : ℕ) : AEMeasurable (F n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hInt n).aestronglyMeasurable.aemeasurable
  have hEq (n : ℕ) : (∫⁻ ω, F n ω ∂P) = ENNReal.ofReal (∫ ω, Y n ω^4 ∂P) := by
    exact (ofReal_integral_eq_lintegral_ofReal (hInt n)
      (Filter.Eventually.of_forall (fun _ => by positivity))).symm
  have hTotal : (∫⁻ ω, ∑' n, F n ω ∂P) < ∞ := by
    rw [lintegral_tsum hF]
    simp_rw [hEq]
    exact hs.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hF) hTotal.ne] with ω hω
  have hsum : Summable (fun n => Y n ω^4) := by
    have hh := ENNReal.summable_toReal hω.ne
    exact hh.congr (fun n => by
      dsimp only [F]
      rw [ENNReal.toReal_ofReal (by positivity)])
  refine ⟨hsum,?_⟩
  have hp := hsum.tendsto_atTop_zero
  have he (r : ℝ) : Real.sqrt (Real.sqrt (r^4)) = |r| := by
    rw [show r^4=(r^2)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg r),
      Real.sqrt_sq_eq_abs]
  have hh : Tendsto (fun n => |Y n ω|) atTop (𝓝 0) := by
    simpa only [he,Real.sqrt_zero] using hp.sqrt.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)

/-- Corrected archive: zero means are the additional hypothesis absent from
ch-rappels495–501. Every moment and summability interface is derived from
independence and the one uniform fourth-moment bound. -/
theorem archivedL4Centered_corrected_source_theorem (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 4 P) (h0 : ∀ k, (∫ ω, X k ω ∂P)=0)
    (hBound : ∃ C : ℝ, ∀ k, (∫ ω, X k ω^4 ∂P) ≤ C) :
    IsBigO atTop (fun n => ∫ ω, archivedL4CenteredAverage X n ω^4 ∂P)
      (fun n : ℕ => 1/(n:ℝ)^2) ∧
    Summable (fun n => ∫ ω, archivedL4CenteredAverage X n ω^4 ∂P) ∧
    (∀ᵐ ω ∂P, Summable (fun n => archivedL4CenteredAverage X n ω^4) ∧
      Tendsto (fun n => archivedL4CenteredAverage X n ω) atTop (𝓝 0)) := by
  obtain ⟨C,hC⟩ := hBound
  have hs := archivedL4CenteredAverage_fourth_moment_summable X hm hi hX h0 C hC
  exact ⟨archivedL4CenteredAverage_fourth_moment_bigO X hm hi hX h0 C hC,hs,
    archivedL4Centered_summable_moments_ae (archivedL4CenteredAverage X)
      (fun n => archivedL4Centered_integrable_pow (archivedL4CenteredAverage_memLp X hX n) 4
        (by omega)) hs⟩
end ProSto.Basics
