import ProSto.Brownian.DonskerOriginalUnitModulus

/-! The derived finite-variance modulus bound in actual compact-horizon
time coordinates. The horizon is positive; the full path starts at zero,
and positive integer horizons exhaust all nonnegative times. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def donskerNormalizeTime (R : ℝ≥0) (hR : 0 < R) (t : ℝ≥0) (ht : t ≤ R) : unitInterval :=
  ⟨(t : ℝ)/(R : ℝ), div_nonneg t.2 R.2, (div_le_one (show (0 : ℝ) < R from hR)).mpr ht⟩

theorem donskerNormalizeTime_scale (R : ℝ≥0) (hR : 0 < R) (t : ℝ≥0) (ht : t ≤ R) :
    R*kolconUnitTime (donskerNormalizeTime R hR t ht) = t := by
  apply NNReal.eq
  change (R : ℝ)*((t : ℝ)/(R : ℝ)) = (t : ℝ)
  exact mul_div_cancel₀ _ (show (R : ℝ) ≠ 0 from (show (0 : ℝ)<R from hR).ne')

theorem donskerNormalizeTime_dist (R : ℝ≥0) (hR : 0 < R) (s t : ℝ≥0) (hs : s ≤ R) (ht : t ≤ R) :
    dist (donskerNormalizeTime R hR s hs) (donskerNormalizeTime R hR t ht) = dist s t/(R : ℝ) := by
  simp only [Subtype.dist_eq, Real.dist_eq, NNReal.dist_eq, donskerNormalizeTime]
  rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ)<R from hR)]

theorem donsker_original_uniform_compact_modulus {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (v : ℝ) (hv : 0 < v) (R : ℝ≥0) (hR : 0 < R)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      P {ω | ∃ s t : ℝ≥0, s ≤ R ∧ t ≤ R ∧ dist s t ≤ δ ∧
        η < |donskerWalk X v n s ω - donskerWalk X v n t ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨J,hJ⟩ := donsker_original_uniform_unit_modulus P X hm hi heq hL2 hc v hv R η ε hη hε
  refine ⟨(R : ℝ)/(2 : ℝ)^J, by positivity, fun n => ?_⟩
  have hsub : {ω | ∃ s t : ℝ≥0, s ≤ R ∧ t ≤ R ∧ dist s t ≤ (R : ℝ)/(2 : ℝ)^J ∧
      η < |donskerWalk X v n s ω - donskerWalk X v n t ω|} ⊆
      {ω | ∃ s t : unitInterval, dist s t ≤ 1/(2 : ℝ)^J ∧
        η < |donskerWalk X v n (R*kolconUnitTime s) ω -
          donskerWalk X v n (R*kolconUnitTime t) ω|} := by
    rintro ω ⟨s,t,hs,ht,hd,hl⟩
    refine ⟨donskerNormalizeTime R hR s hs, donskerNormalizeTime R hR t ht, ?_, ?_⟩
    · rw [donskerNormalizeTime_dist]
      apply (div_le_iff₀ (show (0 : ℝ)<R from hR)).mpr
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hd
    · simpa only [donskerNormalizeTime_scale] using hl
  exact (measure_mono hsub).trans (hJ n)

end ProSto.Brownian
