import ProSto.Brownian.KolmogorovDyadicGridMoments

/-! Quantitative probability of any bad fine dyadic edge. The fourth
moment input is used only as a proved bounded-process interface; the final
Donsker theorem will not assume such a moment for the original increments. -/
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def donskerDyadicRatio : ℝ≥0∞ := (2 : ℝ≥0∞)^(-(1/8 : ℝ))
def donskerDyadicTailRatio : ℝ≥0∞ := (2 : ℝ≥0∞)^(-(1/2 : ℝ))

theorem donskerDyadicRatio_lt_one : donskerDyadicRatio < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem donskerDyadicTailRatio_lt_one : donskerDyadicTailRatio < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem donskerDyadicRatio_pow (j : ℕ) :
    donskerDyadicRatio^j = (2 : ℝ≥0∞)^(-(1/8 : ℝ)*j) := by
  rw [donskerDyadicRatio, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]

theorem donskerDyadicTailRatio_pow (j : ℕ) :
    donskerDyadicTailRatio^j = (2 : ℝ≥0∞)^(-(j : ℝ)*(1-(1/8 : ℝ)*4)) := by
  rw [donskerDyadicTailRatio, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  ring

def donskerBadDyadic {Ω : Type*} (F : ℝ≥0 → Ω → ℝ) (J : ℕ) : Set Ω :=
  {ω | ∃ j ≥ J, ∃ i : Fin (2^j), donskerDyadicRatio^j ≤ kolconDyadicEdge F j i ω}

theorem donsker_bad_dyadic_level_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (F s ω) (F t ω)^(4 : ℝ)) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (F s ω) (F t ω)^(4 : ℝ) ∂P) ≤ c*(edist s t)^(2 : ℝ))
    (j : ℕ) : P {ω | ∃ i : Fin (2^j), donskerDyadicRatio^j ≤ kolconDyadicEdge F j i ω} ≤
      c*donskerDyadicTailRatio^j := by
  have hgrid (i : Fin (2^j)) : (∫⁻ ω, kolconDyadicEdge F j i ω^(4 : ℝ) ∂P) ≤
      c*(2 : ℝ≥0∞)^(-(j : ℝ)*(1+1)) := by
    have hh := hbound (kolconDyadicTime j (i.val+1)) (kolconDyadicTime j i.val)
    rw [kolconDyadicTime_edist, ← ENNReal.rpow_mul] at hh
    convert hh using 1
    congr 1
    congr 1
    ring
  have hh := kolcon_dyadic_edge_markov P j (kolconDyadicEdge F j) 4 1 (1/8) (by norm_num) c
    (fun i => hm _ _) hgrid
  simpa only [donskerDyadicRatio_pow, donskerDyadicTailRatio_pow] using hh

theorem donsker_bad_dyadic_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (F s ω) (F t ω)^(4 : ℝ)) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (F s ω) (F t ω)^(4 : ℝ) ∂P) ≤ c*(edist s t)^(2 : ℝ))
    (J : ℕ) : P (donskerBadDyadic F J) ≤ c*donskerDyadicTailRatio^J/(1-donskerDyadicTailRatio) := by
  have he : donskerBadDyadic F J = ⋃ m : ℕ,
      {ω | ∃ i : Fin (2^(J+m)), donskerDyadicRatio^(J+m) ≤ kolconDyadicEdge F (J+m) i ω} := by
    ext ω
    constructor
    · rintro ⟨j,hj,i,hi⟩
      apply mem_iUnion.mpr
      refine ⟨j-J, ?_⟩
      have hEq : J+(j-J)=j := Nat.add_sub_of_le hj
      change ∃ i : Fin (2^(J+(j-J))), donskerDyadicRatio^(J+(j-J)) ≤
        kolconDyadicEdge F (J+(j-J)) i ω
      rw [hEq]
      exact ⟨i,hi⟩
    · intro h
      obtain ⟨m,hm⟩ := mem_iUnion.mp h
      obtain ⟨i,hi⟩ := hm
      exact ⟨J+m, by omega, i, hi⟩
  rw [he]
  calc
    _ ≤ ∑' m : ℕ, P {ω | ∃ i : Fin (2^(J+m)),
        donskerDyadicRatio^(J+m) ≤ kolconDyadicEdge F (J+m) i ω} := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, c*donskerDyadicTailRatio^(J+m) :=
      ENNReal.tsum_le_tsum (fun m => donsker_bad_dyadic_level_bound P F c hm hbound (J+m))
    _ = _ := by
      simp_rw [pow_add, ← mul_assoc]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      rfl

theorem donsker_dyadic_tail_bound_zero (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Tendsto (fun J : ℕ => c*donskerDyadicTailRatio^J/(1-donskerDyadicTailRatio)) atTop (𝓝 0) := by
  have hr := donskerDyadicTailRatio_lt_one
  have hK : c/(1-donskerDyadicTailRatio) ≠ ∞ := by
    finiteness [(tsub_pos_iff_lt.mpr hr).ne']
  have hh := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Or.inr hK)
  simp only [zero_mul] at hh
  apply hh.congr'
  exact Eventually.of_forall fun J => by simp only [div_eq_mul_inv]; ring

end ProSto.Brownian
