import ProSto.Poisson.OrderStatisticsUniformIntervalSimplex

/-! Volume-preserving actual coordinate splits for finite sorted vectors.
These are coordinate permutations and product identifications, with no
order-statistic or marginal-density assumption. -/
open MeasureTheory
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformCoordinateSplit (a b : ℕ) :
    (Fin (a+b) → ℝ) ≃ᵐ ((Fin a → ℝ) × (Fin b → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))

theorem orderStatisticsUniformCoordinateSplit_preserves_volume (a b : ℕ) :
    MeasurePreserving (orderStatisticsUniformCoordinateSplit a b) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin a ⊕ Fin b => (volume : Measure ℝ))
      finSumFinEquiv.symm)

@[simp] theorem orderStatisticsUniformCoordinateSplit_left (a b : ℕ)
    (w : Fin (a+b) → ℝ) (i : Fin a) :
    (orderStatisticsUniformCoordinateSplit a b w).1 i = w (Fin.castAdd b i) := by
  simp [orderStatisticsUniformCoordinateSplit, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, finSumFinEquiv]

@[simp] theorem orderStatisticsUniformCoordinateSplit_right (a b : ℕ)
    (w : Fin (a+b) → ℝ) (i : Fin b) :
    (orderStatisticsUniformCoordinateSplit a b w).2 i = w (Fin.natAdd a i) := by
  simp [orderStatisticsUniformCoordinateSplit, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, finSumFinEquiv]

end ProSto.Poisson
