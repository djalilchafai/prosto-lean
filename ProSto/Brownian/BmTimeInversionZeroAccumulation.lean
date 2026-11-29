import ProSto.Brownian.TimeInversionComplete

/-!
# Zeros accumulate at zero after time inversion

Source: `ch-brownien.tex:944–945`. The source applies time inversion to the
unbounded zero set of Brownian motion. This file isolates that pathwise
implication: an unbounded set of zeros of `B` gives zeros of `t ↦ t B_(1/t)`
arbitrarily close to zero. The probabilistic derivation of the unbounded zero
set is supplied by `bmprop`, not reproved here.
-/

namespace ProSto.Brownian

open scoped NNReal

/-- Inverting time sends an unbounded zero set to zeros arbitrarily close to
zero. This is the pathwise step following the time-inversion corollary. -/
theorem timeInverted_zeros_arbitrarily_close
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hZerosUnbounded : ∀ R : ℝ≥0, ∃ u : ℝ≥0, R < u ∧ B u ω = 0) :
    ∀ ε : ℝ≥0, 0 < ε →
      ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ timeInvertedPath B t ω = 0 := by
  intro ε hε
  obtain ⟨u, hRltu, huZero⟩ := hZerosUnbounded (ε⁻¹)
  have huPos : 0 < u := lt_trans (by positivity : 0 < ε⁻¹) hRltu
  let t : ℝ≥0 := u⁻¹
  have htPos : 0 < t := inv_pos.mpr huPos
  have htSmall : t < ε := by
    have hrecip : (1 : ℝ≥0) / u < (1 : ℝ≥0) / (ε⁻¹) :=
      one_div_lt_one_div_of_lt (by positivity : 0 < ε⁻¹) hRltu
    simpa [t, one_div_one_div] using hrecip
  have hInvertedZero : timeInvertedPath B t ω = 0 := by
    simp [timeInvertedPath, t, huZero]
  exact ⟨t, htPos, htSmall, hInvertedZero⟩

end ProSto.Brownian
