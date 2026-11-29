import ProSto.Poisson.OrderStatisticsUniformFiniteFubini

/-! Actual volume-preserving parametrization by the adjacent coordinates
and their lower/upper blocks. -/
open MeasureTheory
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformFourReorder (a b : ℕ) :
    ((ℝ × ℝ) × ((Fin a → ℝ) × (Fin b → ℝ))) ≃ᵐ
      ((Fin a → ℝ) × (ℝ × (ℝ × (Fin b → ℝ)))) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc)))

theorem orderStatisticsUniformFourReorder_preserves_volume (a b : ℕ) :
    MeasurePreserving (orderStatisticsUniformFourReorder a b) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        ((ℝ × ℝ) × ((Fin a → ℝ) × (Fin b → ℝ))) ≃ᵐ
        (((ℝ × ℝ) × (Fin a → ℝ)) × (Fin b → ℝ))) volume volume :=
    (measurePreserving_prodAssoc volume volume volume).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Fin b → ℝ)) :
        (((ℝ × ℝ) × (Fin a → ℝ)) × (Fin b → ℝ)) ≃ᵐ
        (((Fin a → ℝ) × (ℝ × ℝ)) × (Fin b → ℝ))) volume volume :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id volume)
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (((Fin a → ℝ) × (ℝ × ℝ)) × (Fin b → ℝ)) ≃ᵐ
        ((Fin a → ℝ) × ((ℝ × ℝ) × (Fin b → ℝ)))) volume volume :=
    measurePreserving_prodAssoc volume volume volume
  have h4 : MeasurePreserving
      ((MeasurableEquiv.refl (Fin a → ℝ)).prodCongr MeasurableEquiv.prodAssoc :
        ((Fin a → ℝ) × ((ℝ × ℝ) × (Fin b → ℝ))) ≃ᵐ
        ((Fin a → ℝ) × (ℝ × (ℝ × (Fin b → ℝ))))) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_prodAssoc volume volume volume)
  exact h4.comp (h3.comp (h2.comp h1))

def orderStatisticsUniformConsEquiv (b : ℕ) :
    (ℝ × (Fin b → ℝ)) ≃ᵐ (Fin (b+1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b+1) => ℝ) 0).symm

@[simp] theorem orderStatisticsUniformConsEquiv_apply (b : ℕ)
    (p : ℝ × (Fin b → ℝ)) :
    orderStatisticsUniformConsEquiv b p = Fin.cons p.1 p.2 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [orderStatisticsUniformConsEquiv]

theorem orderStatisticsUniformConsEquiv_preserves_volume (b : ℕ) :
    MeasurePreserving (orderStatisticsUniformConsEquiv b) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (b+1) => ℝ) 0).symm

def orderStatisticsUniformPairParametrization (a b : ℕ) :
    ((ℝ × ℝ) × ((Fin a → ℝ) × (Fin b → ℝ))) ≃ᵐ (Fin (a+(b+2)) → ℝ) :=
  (orderStatisticsUniformFourReorder a b).trans
    (((MeasurableEquiv.refl _).prodCongr
      (((MeasurableEquiv.refl _).prodCongr (orderStatisticsUniformConsEquiv b)).trans
        (orderStatisticsUniformConsEquiv (b+1)))).trans
      (orderStatisticsUniformCoordinateSplit a (b+2)).symm)

@[simp] theorem orderStatisticsUniformPairParametrization_apply (a b : ℕ)
    (p : (ℝ × ℝ) × ((Fin a → ℝ) × (Fin b → ℝ))) :
    orderStatisticsUniformPairParametrization a b p =
      Fin.append p.2.1 (Fin.cons p.1.1 (Fin.cons p.1.2 p.2.2)) := by
  simp [orderStatisticsUniformPairParametrization, orderStatisticsUniformFourReorder,
    MeasurableEquiv.prodAssoc, MeasurableEquiv.prodComm,
    MeasurableEquiv.prodCongr, MeasurableEquiv.refl, Equiv.prodCongr]

theorem orderStatisticsUniformPairParametrization_preserves_volume (a b : ℕ) :
    MeasurePreserving (orderStatisticsUniformPairParametrization a b) volume volume := by
  have h1 := (orderStatisticsUniformConsEquiv_preserves_volume (b+1)).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (orderStatisticsUniformConsEquiv_preserves_volume b))
  have h2 := (MeasurePreserving.id (volume : Measure (Fin a → ℝ))).prod h1
  exact (orderStatisticsUniformCoordinateSplit_preserves_volume a (b+2)).symm.comp
    (h2.comp (orderStatisticsUniformFourReorder_preserves_volume a b))

end ProSto.Poisson
