import ProSto.Brownian.DonskerFloorClock
import Mathlib.Probability.IdentDistrib

/-! Actual moving blocks of the original iid family have the laws of
initial blocks of the same lengths. This is derived from the genuine
countable product laws; no independent copy or coupling is assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_iid_shift_sum_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (a m : ℕ) :
    IdentDistrib (fun ω => ∑ k ∈ Finset.range m, X (a+k) ω)
      (fun ω => ∑ k ∈ Finset.range m, X k ω) P P := by
  let ν := P.map (X 0)
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).mpr inferInstance
  have hl (n : ℕ) : HasLaw (X n) ν P := ⟨(hm n).aemeasurable, (heq n).map_eq⟩
  have hwhole := hi.hasLaw_infinitePi hl
    (aemeasurable_pi_iff.mpr fun n => (hm n).aemeasurable)
  have hshift := (hi.precomp (show Function.Injective (fun k : ℕ => a+k) from
    fun i j h => Nat.add_left_cancel h)).hasLaw_infinitePi (fun k => hl (a+k))
      (aemeasurable_pi_iff.mpr fun n => (hm (a+n)).aemeasurable)
  have he : IdentDistrib (fun ω k => X (a+k) ω) (fun ω k => X k ω) P P :=
    ⟨hshift.aemeasurable, hwhole.aemeasurable, hshift.map_eq.trans hwhole.map_eq.symm⟩
  exact he.comp (u := fun x : ℕ → ℝ => ∑ k ∈ Finset.range m, x k)
    (Finset.measurable_sum _ (fun k _ => measurable_pi_apply k))

def donskerBlockSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ)
    (s t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (donskerFloorClock n t - donskerFloorClock n s),
    X (donskerFloorClock n s + k) ω

theorem donskerBlockSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (n : ℕ) (s t : ℝ≥0) :
    Measurable (donskerBlockSum X n s t) := Finset.measurable_sum _ (fun k _ => hm _)

theorem donsker_block_sum_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) (s t : ℝ≥0) (c : ℝ) :
    IdentDistrib (fun ω => donskerBlockSum X n s t ω / c)
      (fun ω => (∑ k ∈ Finset.range (donskerFloorClock n t - donskerFloorClock n s), X k ω) / c) P P :=
  (donsker_iid_shift_sum_identDistrib P X hm hi heq (donskerFloorClock n s)
    (donskerFloorClock n t - donskerFloorClock n s)).comp (u := fun y : ℝ => y/c) (by fun_prop)

end ProSto.Brownian
