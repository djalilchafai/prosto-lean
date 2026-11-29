import ProSto.Brownian.BrownianIndependentUnitBlocks

/-! The exact independent-unit-copy juxtaposition printed at 1303–1313.
The endpoint process is defined by that finite sum. Its AE agreement with the
auxiliary [0,t] Hilbert indicator series is proved, not used as a replacement
definition; on [0,1] it agrees AE with the first constructed unit block. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

def brownianJuxtapositionIndex (t : ℝ≥0) : ℕ := Nat.floor (t : ℝ)

def brownianJuxtapositionRemainder (t : ℝ≥0) : unitInterval :=
  ⟨(t : ℝ)-(brownianJuxtapositionIndex t : ℝ),
    ⟨by exact sub_nonneg.mpr (Nat.floor_le (NNReal.coe_nonneg t)),
      by have hh := Nat.lt_floor_add_one (t : ℝ); dsimp [brownianJuxtapositionIndex]; linarith⟩⟩

theorem brownianUnitBlockVector_endpoint_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, brownianUnitBlockVector k 1) = brownianIntervalVector 0 N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, brownianIntervalVector,
      Ioc_self, indicatorConstLp_empty]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [brownianUnitBlockVector, Set.Icc.coe_one, Nat.cast_add, Nat.cast_one]
    exact brownianIntervalVector_add (Nat.cast_nonneg _) (by linarith)

theorem brownianJuxtaposition_vector (t : ℝ≥0) :
    (∑ k ∈ Finset.range (brownianJuxtapositionIndex t), brownianUnitBlockVector k 1) +
      brownianUnitBlockVector (brownianJuxtapositionIndex t) (brownianJuxtapositionRemainder t) =
        brownianTimeVector t := by
  rw [brownianUnitBlockVector_endpoint_sum]
  change brownianIntervalVector 0 (brownianJuxtapositionIndex t) +
    brownianIntervalVector (brownianJuxtapositionIndex t)
      ((brownianJuxtapositionIndex t : ℝ)+((t : ℝ)-(brownianJuxtapositionIndex t : ℝ))) =
        brownianIntervalVector 0 t
  rw [add_sub_cancel]
  exact brownianIntervalVector_add (Nat.cast_nonneg _) (Nat.floor_le (NNReal.coe_nonneg t))

/-- Actual source finite-sum juxtaposition, with constructed iid unit blocks. -/
def brownianSourceJuxtaposition (t : ℝ≥0) (ω : PreBrownianNormalSample) : ℝ :=
  (∑ k ∈ Finset.range (brownianJuxtapositionIndex t), brownianActualUnitBlock k 1 ω) +
    brownianActualUnitBlock (brownianJuxtapositionIndex t) (brownianJuxtapositionRemainder t) ω

theorem brownianSourceJuxtaposition_measurable (t : ℝ≥0) : Measurable (brownianSourceJuxtaposition t) := by
  unfold brownianSourceJuxtaposition
  exact (Finset.measurable_sum _ (fun k _ => brownianActualUnitBlock_measurable k 1)).add
    (brownianActualUnitBlock_measurable _ _)

/-- The telescoping interval decomposition identifies the law of the actual source sum. -/
theorem brownianSourceJuxtaposition_eq_indicator (t : ℝ≥0) :
    brownianSourceJuxtaposition t =ᵐ[preBrownianNormalProduct] brownianAuxiliaryIndicatorProcess t := by
  have hs := actualHilbertGaussianVariable_finsetSum ActualBrownianHilbert
    (Finset.range (brownianJuxtapositionIndex t)) (fun k => brownianUnitBlockVector k 1)
  have ha := actualHilbertGaussianVariable_add ActualBrownianHilbert
    (∑ k ∈ Finset.range (brownianJuxtapositionIndex t), brownianUnitBlockVector k 1)
    (brownianUnitBlockVector (brownianJuxtapositionIndex t) (brownianJuxtapositionRemainder t))
  rw [brownianJuxtaposition_vector] at ha
  filter_upwards [hs, ha] with ω hsω haω
  change brownianAuxiliaryIndicatorProcess t ω =
    actualHilbertGaussianVariable ActualBrownianHilbert
      (∑ k ∈ Finset.range (brownianJuxtapositionIndex t), brownianUnitBlockVector k 1) ω +
      brownianActualUnitBlock (brownianJuxtapositionIndex t) (brownianJuxtapositionRemainder t) ω at haω
  rw [haω, hsω]
  rfl

/-- The printed construction agrees with its initial unit copy on [0,1]. -/
theorem brownianSourceJuxtaposition_unit_agreement (u : unitInterval) :
    brownianSourceJuxtaposition (kolconUnitTime u) =ᵐ[preBrownianNormalProduct] brownianActualUnitBlock 0 u := by
  simpa only [brownianActualUnitBlock_zero_aux] using brownianSourceJuxtaposition_eq_indicator (kolconUnitTime u)

/-- The constructed source juxtaposition has the derived pre-Brownian law. -/
theorem brownianSourceJuxtaposition_preBrownian :
    IsPreBrownianReal brownianSourceJuxtaposition preBrownianNormalProduct :=
  brownianAuxiliaryIndicatorProcess_preBrownian.congr
    (fun t => (brownianSourceJuxtaposition_eq_indicator t).symm)

end ProSto.Brownian
