import ProSto.Brownian.DonskerDyadicTails
import ProSto.Brownian.DonskerFineDyadicChaining

/-! A uniform modulus-in-probability estimate, derived from fourth moments
and actual continuous paths. Fine-level edge tails and fine-level chaining
are used together, so no unspecified random Hölder constant is a premise. -/
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def donskerChainConstant : ℝ≥0∞ := donskerDyadicRatio/(1-donskerDyadicRatio) + 1 +
  donskerDyadicRatio/(1-donskerDyadicRatio)

theorem donskerChainConstant_finite : donskerChainConstant ≠ ∞ := by
  have hq := donskerDyadicRatio_lt_one
  unfold donskerChainConstant
  finiteness [(tsub_pos_iff_lt.mpr hq).ne']

theorem donsker_chain_modulus_zero :
    Tendsto (fun J : ℕ => donskerChainConstant*donskerDyadicRatio^J) atTop (𝓝 0) := by
  have hh := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one donskerDyadicRatio_lt_one)
    (Or.inr donskerChainConstant_finite)
  simpa only [zero_mul, mul_zero, mul_comm] using hh

theorem donsker_uniform_unit_modulus {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℕ → ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hcont : ∀ n ω, Continuous (fun t => F n t ω))
    (hm : ∀ n s t, AEMeasurable (fun ω => edist (F n s ω) (F n t ω)^(4 : ℝ)) P)
    (hbound : ∀ n s t, (∫⁻ ω, edist (F n s ω) (F n t ω)^(4 : ℝ) ∂P) ≤ c*(edist s t)^(2 : ℝ))
    (η ε : ℝ≥0∞) (hη : 0 < η) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n : ℕ,
      P {ω | ∃ s t : unitInterval, dist s t ≤ 1/(2 : ℝ)^J ∧
        η < edist (F n (kolconUnitTime s) ω) (F n (kolconUnitTime t) ω)} ≤ ε := by
  obtain ⟨J,hJ⟩ := ((donsker_dyadic_tail_bound_zero c hc).eventually (gt_mem_nhds hε)).and
    (donsker_chain_modulus_zero.eventually (gt_mem_nhds hη)) |>.exists
  refine ⟨J, fun n => ?_⟩
  have hsub : {ω | ∃ s t : unitInterval, dist s t ≤ 1/(2 : ℝ)^J ∧
      η < edist (F n (kolconUnitTime s) ω) (F n (kolconUnitTime t) ω)} ⊆ donskerBadDyadic (F n) J := by
    rintro ω ⟨s,t,hd,hl⟩
    by_contra hb
    have hEdge (j : ℕ) (hj : J ≤ j) (i : Fin (2^j)) :
        edist (F n (kolconDyadicTime j (i.val+1)) ω) (F n (kolconDyadicTime j i.val) ω) ≤
          donskerDyadicRatio^j :=
      (lt_of_not_ge (fun h => hb ⟨j,hj,i,h⟩)).le
    have hh := donsker_fine_dyadic_modulus (fun t => F n t ω) (hcont n ω)
      donskerDyadicRatio J hEdge s t hd
    have hsmall : edist (F n (kolconUnitTime s) ω) (F n (kolconUnitTime t) ω) < η := hh.trans_lt hJ.2
    exact (lt_irrefl η) (hl.trans hsmall)
  exact ((measure_mono hsub).trans (donsker_bad_dyadic_tail_bound P (F n) c (hm n) (hbound n) J)).trans hJ.1.le

end ProSto.Brownian
