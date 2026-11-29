import ProSto.Brownian.MBSLLNDyadicMarkovBound

/-! Markov's inequality for actual nonnegative original-space L² errors.
This is used after deriving the compact-horizon truncation error moments. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_nonnegative_L2_markov {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → Ω → ℝ) (n : ℕ) (hm : Measurable (S n))
    (hpos : ∀ ω, 0 ≤ S n ω) (hInt : Integrable (fun ω => (S n ω)^2) P)
    (η : ℝ) (hη : 0 < η) :
    P {ω | η < S n ω} ≤ ENNReal.ofReal ((∫ ω, (S n ω)^2 ∂P) / η^2) := by
  have hh := dyadicBlockSup_measure_lt_le_lintegral (μ := P) S n η hη hm hpos
  have he : ENNReal.ofReal (∫ ω, (S n ω)^2 ∂P) = ∫⁻ ω, ENNReal.ofReal ((S n ω)^2) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← he, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hη)] at hh
  exact hh

end ProSto.Brownian
