import ProSto.Brownian.DonskerBoundedIncrementMoments

/-! The actual bounded polygonal processes have finite fourth moments at
all times, and the uniform compact-scaled Kolmogorov moment estimate. -/
open MeasureTheory ProbabilityTheory Filter ProSto.Basics
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donskerWalk_memLp_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (B : ℝ) (hB : ∀ k ω, |X k ω| ≤ B) (v : ℝ) (n : ℕ) (t : ℝ≥0) (p : ℝ≥0∞) :
    MemLp (donskerWalk X v n t) p P := by
  have hX (k : ℕ) : MemLp (X k) p P := MemLp.of_bound (hm k).aestronglyMeasurable B
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hB k ω)
  let m := ⌊(((n : ℝ≥0)*t : ℝ≥0) : ℝ)⌋₊
  have hS : MemLp (fun ω => donskerPolygonal (fun k => X k ω) ((n : ℝ≥0)*t)) p P :=
    (memLp_finsetSum _ (fun k _ => hX k)).add
      ((hX m).const_smul ((((n : ℝ≥0)*t : ℝ≥0) : ℝ) - m))
  convert hS.const_smul (Real.sqrt ((n : ℝ)*v))⁻¹ using 1
  funext ω
  simp only [donskerWalk, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem donsker_bounded_increment_fourth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hc : ∀ k, (∫ ω, X k ω ∂P) = 0) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k ω, |X k ω| ≤ B) (v : ℝ) (hv : 0 < v)
    (n : ℕ) (s t : ℝ≥0) :
    (∫ ω, (donskerWalk X v n t ω - donskerWalk X v n s ω)^4 ∂P) ≤
      (3*B^4/v^2)*((t : ℝ)-(s : ℝ))^2 := by
  rcases le_total s t with hst | hts
  · exact donsker_bounded_increment_fourth_ordered P X hm hi hc B hB0 hB v hv n s t hst
  · have hh := donsker_bounded_increment_fourth_ordered P X hm hi hc B hB0 hB v hv n t s hts
    convert hh using 1
    · congr 1
      funext ω
      ring
    · ring

theorem donsker_edist_even_pow (x y : ℝ) (k : ℕ) :
    edist x y ^ ((2*k : ℕ) : ℝ) = ENNReal.ofReal ((x-y)^(2*k)) := by
  rw [ENNReal.rpow_natCast, edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _)]
  congr 1
  simp only [pow_mul, sq_abs]

theorem donsker_time_edist_sq (s t : ℝ≥0) :
    edist s t ^ (2 : ℝ) = ENNReal.ofReal (((s : ℝ)-(t : ℝ))^2) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, edist_dist,
    NNReal.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem donsker_bounded_scaled_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hc : ∀ k, (∫ ω, X k ω ∂P) = 0) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k ω, |X k ω| ≤ B) (v : ℝ) (hv : 0 < v)
    (R : ℝ≥0) (n : ℕ) (s t : ℝ≥0) :
    (∫⁻ ω, edist (donskerWalk X v n (R*s) ω) (donskerWalk X v n (R*t) ω)^(4 : ℝ) ∂P) ≤
      ENNReal.ofReal ((3*B^4/v^2)*(R : ℝ)^2) * (edist s t)^(2 : ℝ) := by
  have hL4 := (donskerWalk_memLp_bounded P X hm B hB v n (R*s) 4).sub
    (donskerWalk_memLp_bounded P X hm B hB v n (R*t) 4)
  have hInt := archivedL4Centered_integrable_pow hL4 4 (by norm_num)
  have hReal : (∫ ω, (donskerWalk X v n (R*s) ω - donskerWalk X v n (R*t) ω)^4 ∂P) ≤
      ((3*B^4/v^2)*(R : ℝ)^2)*((s : ℝ)-(t : ℝ))^2 := by
    have hh := donsker_bounded_increment_fourth P X hm hi hc B hB0 hB v hv n (R*t) (R*s)
    convert hh using 1
    push_cast
    ring
  calc
    _ = ENNReal.ofReal (∫ ω, (donskerWalk X v n (R*s) ω - donskerWalk X v n (R*t) ω)^4 ∂P) := by
      simp_rw [show ∀ x y : ℝ, edist x y ^ (4 : ℝ) = ENNReal.ofReal ((x-y)^4) from
        fun x y => donsker_edist_even_pow x y 2]
      exact (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (((3*B^4/v^2)*(R : ℝ)^2)*((s : ℝ)-(t : ℝ))^2) := ENNReal.ofReal_le_ofReal hReal
    _ = _ := by rw [donsker_time_edist_sq, ← ENNReal.ofReal_mul (by positivity)]

end ProSto.Brownian
