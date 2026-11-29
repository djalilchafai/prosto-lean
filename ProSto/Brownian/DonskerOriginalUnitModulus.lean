import ProSto.Brownian.DonskerBoundedModulus
import ProSto.Brownian.DonskerTruncationApproximation
import ProSto.Brownian.DonskerL2Markov

/-! Uniform modulus in probability for the original finite-variance walk.
Bounded-truncation moduli and the actual compact L² approximation are
combined before any trajectory tightness or weak-limit conclusion. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_original_uniform_unit_modulus {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (v : ℝ) (hv : 0 < v) (R : ℝ≥0)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n : ℕ,
      P {ω | ∃ s t : unitInterval, dist s t ≤ 1/(2 : ℝ)^J ∧
        η < |donskerWalk X v n (R*kolconUnitTime s) ω -
          donskerWalk X v n (R*kolconUnitTime t) ω|} ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨m,hmApprox⟩ := donsker_uniform_centered_truncation_L2 P X hm hi heq hL2 hc v hv R
    ((ε/2)*(η/4)^2) (by positivity)
  let T := donskerCenteredTruncate P X m
  obtain ⟨J,hJ⟩ := donsker_bounded_uniform_unit_modulus P T
    (donskerCenteredTruncate_measurable P X hm m) (donskerCenteredTruncate_independent P X hi m)
    (donskerCenteredTruncate_mean_zero P X hm heq m) (2*donskerCutoff m) (mul_nonneg (by norm_num) (donskerCutoff_pos m).le)
    (donskerCenteredTruncate_bound P X m) v hv R
    (ENNReal.ofReal (η/2)) (ENNReal.ofReal (ε/2)) (by positivity) (by positivity)
  let E := fun n ω => ‖donskerHorizonWalk X v n R ω - donskerHorizonWalk T v n R ω‖
  have hEmeas (n : ℕ) : Measurable (E n) :=
    ((donskerHorizonWalk_measurable X hm v n R).sub
      (donskerHorizonWalk_measurable T (donskerCenteredTruncate_measurable P X hm m) v n R)).norm
  have hE (n : ℕ) : P {ω | η/4 < E n ω} ≤ ENNReal.ofReal (ε/2) := by
    have hMom := hmApprox m le_rfl n
    have hh := donsker_nonnegative_L2_markov P E n (hEmeas n) (fun _ => norm_nonneg _) hMom.1
      (η/4) (by positivity)
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    exact (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < η/4))).mpr hMom.2.le
  refine ⟨J, fun n => ?_⟩
  let A := {ω | ∃ s t : unitInterval, dist s t ≤ 1/(2 : ℝ)^J ∧
    η < |donskerWalk X v n (R*kolconUnitTime s) ω - donskerWalk X v n (R*kolconUnitTime t) ω|}
  let C := {ω | ∃ s t : unitInterval, dist s t ≤ 1/(2 : ℝ)^J ∧
    ENNReal.ofReal (η/2) < edist (donskerWalk T v n (R*kolconUnitTime s) ω)
      (donskerWalk T v n (R*kolconUnitTime t) ω)}
  let D := {ω | η/4 < E n ω}
  have hsub : A ⊆ C ∪ D := by
    rintro ω ⟨s,t,hd,hl⟩
    by_contra hnot
    have hErr : E n ω ≤ η/4 := le_of_not_gt (fun h => hnot (Or.inr h))
    have hTr : edist (donskerWalk T v n (R*kolconUnitTime s) ω)
        (donskerWalk T v n (R*kolconUnitTime t) ω) ≤ ENNReal.ofReal (η/2) :=
      le_of_not_gt (fun h => hnot (Or.inl ⟨s,t,hd,h⟩))
    have hTrR : |donskerWalk T v n (R*kolconUnitTime s) ω -
        donskerWalk T v n (R*kolconUnitTime t) ω| ≤ η/2 := by
      rw [edist_dist, Real.dist_eq] at hTr
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ η/2)).mp hTr
    have hpoint (u : unitInterval) :
        |donskerWalk X v n (R*kolconUnitTime u) ω - donskerWalk T v n (R*kolconUnitTime u) ω| ≤ E n ω := by
      have hu1 : kolconUnitTime u ≤ 1 := u.2.2
      have huR : R*kolconUnitTime u ≤ R := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hu1 (show (0 : ℝ≥0) ≤ R from bot_le)
      have hh := (donskerHorizonWalk X v n R ω - donskerHorizonWalk T v n R ω).norm_coe_le_norm
        ⟨R*kolconUnitTime u, ⟨bot_le,huR⟩⟩
      exact hh
    have htri := dist_triangle4 (donskerWalk X v n (R*kolconUnitTime s) ω)
      (donskerWalk T v n (R*kolconUnitTime s) ω)
      (donskerWalk T v n (R*kolconUnitTime t) ω)
      (donskerWalk X v n (R*kolconUnitTime t) ω)
    simp only [Real.dist_eq] at htri
    have ht := hpoint t
    rw [abs_sub_comm] at ht
    have hs := hpoint s
    linarith
  calc
    P A ≤ P (C ∪ D) := measure_mono hsub
    _ ≤ P C + P D := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add (hJ n) (hE n)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε/2) (by positivity : 0 ≤ ε/2)]
      congr 1
      ring

end ProSto.Brownian
