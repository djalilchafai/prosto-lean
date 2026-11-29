import ProSto.Brownian.WienerSourceCumulativeShear

/-! The actual triangular cumulative-sum measurable equivalence and its
volume preservation, proved by finite shears. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceWienerCumulative (d : ℕ) : (n : ℕ) → (Fin n → Fin d → ℝ) ≃ᵐ (Fin n → Fin d → ℝ)
  | 0 => MeasurableEquiv.refl _
  | n+1 =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin d → ℝ) 0).trans
      (((MeasurableEquiv.refl _).prodCongr (sourceWienerCumulative d n)).trans
        ((sourceWienerCumulativeShear d n).trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin d → ℝ) 0).symm))

theorem sourceWienerCumulative_volume (d n : ℕ) :
    MeasurePreserving (sourceWienerCumulative d n) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    have hsplit := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Fin d → ℝ) 0
    have hprod := (MeasurePreserving.id (volume : Measure (Fin d → ℝ))).prod ih
    exact hsplit.symm.comp ((sourceWienerCumulativeShear_volume d n).comp (hprod.comp hsplit))

@[simp] theorem sourceWienerCumulative_inverse_head (d n : ℕ) (x : Fin (n+1) → Fin d → ℝ) :
    (sourceWienerCumulative d (n+1)).symm x 0=x 0 := by
  simp [sourceWienerCumulative,sourceWienerCumulativeShear,MeasurableEquiv.piFinSuccAbove,
    Fin.insertNthEquiv,MeasurableEquiv.prodCongr,Fin.tail]

theorem sourceWienerCumulative_inverse_tail (d n : ℕ) (x : Fin (n+1) → Fin d → ℝ) (i : Fin n) :
    (sourceWienerCumulative d (n+1)).symm x i.succ =
      (sourceWienerCumulative d n).symm (fun j => x j.succ-x 0) i := by
  simp [sourceWienerCumulative,sourceWienerCumulativeShear,MeasurableEquiv.piFinSuccAbove,
    Fin.insertNthEquiv,MeasurableEquiv.prodCongr,Fin.tail]

theorem sourceWienerCumulative_inverse_difference (d n : ℕ) (x : Fin (n+1) → Fin d → ℝ) (i : Fin n) :
    (sourceWienerCumulative d (n+1)).symm x i.succ = x i.succ-x i.castSucc := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sourceWienerCumulative_inverse_tail]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [ih]
      ext j
      simp only [Pi.sub_apply,Fin.succ_castSucc]
      ring

end ProSto.Brownian
